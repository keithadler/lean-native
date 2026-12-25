import copy
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import report


def sample_valid_l4_receipt():
    h = 'a' * 64
    return {
        'schema': 'continuity.artifact.v1',
        'source_inventory': report.TREE,
        'program_sha256': report.PROGRAM,
        'fixture_path': report.SIP,
        'root_symbol': 'l_sipRoundV1',
        'helper_symbol': 'l_rotl64Sip',
        'mode': 'hybrid',
        'opt': '-O3',
        'lto': 'off',
        'backend_receipt_is_proof': False,
        'slice_level': 'L4',
        'toolchain': {
            'host_os': 'Linux',
            'host_arch': 'x86_64',
            'target_triple': 'x86_64-unknown-linux-gnu',
            'clang_version': 'clang version 23.1.1',
            'clang_binary_sha256': h,
            'clang_entrypoint_sha256': h,
            'lean_h_sha256': h,
            'libleanshared_so_sha256': h,
            'lean_native_rt_c_sha256': h,
            'lean_native_bin_sha256': h,
        },
        'artifacts': {
            'program_sha256': report.PROGRAM,
            'stock_c_sha256': h,
            'lean_native_rt_bc_sha256': h,
            'lnir_ll_sha256': h,
            'stock_o_sha256': h,
            'lnir_o_sha256': h,
            'elf_sha256': h,
        },
        'abi_checks': {
            'stock_c_overridden_defs_remaining': 0,
            'c_abi_prototypes_verified': ['l_rotl64Sip', 'l_sipRoundV0', 'l_sipRoundV1'],
            'llvm_ir_call_site_ext_attr_safe': True,
        },
        'elf_checks': {
            'link_plan': report.link_plan(has_native=True, stock_main=True),
            'compiled_native_count': 13,
            'global_symbol_overlap': [],
            'lean_main_to_sipRoundV1_relocs': [('R_X86_64_PLT32', 'l_sipRoundV1-0x4')],
            'elf_sipRoundV1_vma': '0x31f0',
            'elf_rotl64Sip_vma': '0x2580',
            'sipRoundV1_text_bytes_hex': report.X86_SIP_ROUND_V1_HEX,
            'rotl64Sip_text_bytes_hex': report.X86_ROTL64_SIP_HEX,
            'sipRoundV1_reloc_count': 0,
            'rotl64Sip_reloc_count': 0,
            'sipRoundV0_text_bytes_hex': report.X86_SIP_ROUND_V0_HEX,
            'rotl32Chacha_text_bytes_hex': report.X86_ROTL32_CHACHA_HEX,
            'sipRoundV0_reloc_count': 0,
            'rotl32Chacha_reloc_count': 0,
            'lean_main_call_rel32_resolved': True,
        },
        'execution_checks': {
            'pinned_vectors': [
                {'x': 1, 'y': 2, 'out': 15032795139},
                {'x': 18446744073709551615, 'y': 1, 'out': 1073750016},
            ],
            'property_vector_count': 39,
            'out_of_range_rejected': True,
        },
        'negative_controls': {
            'swapped_provider_rejected': True,
            'rot18_binary_mutant_live_output': 8590737411,
            'rot18_binary_mutant_rejected_by_byte_gate': True,
            'rot18_binary_mutant_rejected_by_vector_gate': True,
            'unstripped_stock_c_rejected': True,
        },
        'residual_tcb': ['frontend', 'kernel', 'runtime', 'toolchain', 'host'],
    }


class ContinuityTests(unittest.TestCase):
    def test_receipt_is_not_proof(self):
        # The hybrid driver marks retained declarations proved := true for roundtrip eligibility;
        # offline report() must never treat BackendReceipt as an ELF certificate.
        self.assertIn('proved := true', (report.ROOT / 'LeanNative/Driver/BuildExe.lean').read_text())
        data = report.report()
        self.assertEqual(data['schema'], 'continuity.v3')
        for k in ('front', 'lcnf', 'stock', 'object', 'link', 'run'):
            self.assertEqual(data['boundaries'][k]['slice_level'], 'L0')
            self.assertFalse(data['boundaries'][k]['observed'])
        self.assertFalse(data['artifacts'])
        with self.assertRaises(ValueError):
            report.verify_artifact_receipt({'backend': 'hybrid', 'proved_decls': ['l_sipRoundV1']})
        check = subprocess.run([sys.executable, report.__file__, '--require-certified'], capture_output=True)
        self.assertNotEqual(check.returncode, 0)
        self.assertIn(b'no certified production path', check.stderr)

    def test_l3_lnir0_chain_and_axiom_audit_enforced(self):
        data = report.report()
        nodes = data['boundaries']
        self.assertEqual(nodes['ingest']['slice_level'], 'L1')
        self.assertEqual(nodes['heap']['slice_level'], 'L2')
        self.assertTrue(nodes['heap']['slice_proofs'])
        for thm in nodes['heap']['slice_proofs'] + nodes['heap']['related_contracts']:
            self.assertIn('axiom_audit', thm)
        for k in ('opt', 'cone', 'lower', 'attrs', 'print'):
            self.assertEqual(nodes[k]['slice_level'], 'L3')
            self.assertTrue(nodes[k]['slice_proofs'])
            for thm in nodes[k]['slice_proofs'] + nodes[k]['related_contracts']:
                self.assertIn('axiom_audit', thm)
        self.assertEqual([p['id'] for p in data['certified_paths']], ['lnir0_to_emitted_llvm_ir'])

        # Dropping a cited theorem from AxiomAudit.pureKernelTheorems must fail closed
        audited = report.load_pure_kernel_audit_set()
        self.assertIn('LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct', audited)
        incomplete = audited - {'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct'}
        with patch.object(report, 'load_pure_kernel_audit_set', return_value=incomplete):
            with self.assertRaisesRegex(ValueError, 'not registered in AxiomAudit.pureKernelTheorems'):
                report.report()

    def test_authenticated_l4_receipt_preserves_frontend_tcb_boundary(self):
        rec = sample_valid_l4_receipt()
        data = report.report(artifact_receipt=rec)
        nodes = data['boundaries']
        for k in ('front', 'lcnf'):
            self.assertEqual(nodes[k]['slice_level'], 'L0')
            self.assertFalse(nodes[k]['observed'])
        self.assertEqual(nodes['ingest']['slice_level'], 'L1')
        self.assertEqual(nodes['heap']['slice_level'], 'L2')
        for k in ('stock', 'object', 'link', 'run'):
            self.assertEqual(nodes[k]['slice_level'], 'L4')
            self.assertTrue(nodes[k]['observed'])
        self.assertEqual(
            [p['id'] for p in data['certified_paths']],
            ['lnir0_to_emitted_llvm_ir', 'lnir0_to_validated_x86_64_elf'],
        )
        # Claiming verified coverage on front or lcnf is always rejected
        for front_key in ('front', 'lcnf'):
            bad = copy.deepcopy(data)
            bad['boundaries'][front_key]['slice_level'] = 'L3'
            with self.assertRaisesRegex(ValueError, 'frontend TCB'):
                report.validate(bad)

        # Tampering with .text bytes or mutant dispatch output in receipt must fail closed
        bad_bytes = copy.deepcopy(rec)
        bad_bytes['elf_checks']['sipRoundV1_text_bytes_hex'] = 'c3'
        with self.assertRaises(ValueError):
            report.report(artifact_receipt=bad_bytes)

        bad_mut = copy.deepcopy(rec)
        bad_mut['negative_controls']['rot18_binary_mutant_live_output'] = 15032795139
        with self.assertRaises(ValueError):
            report.report(artifact_receipt=bad_mut)

        for reloc_key in ('sipRoundV0_reloc_count', 'rotl32Chacha_reloc_count'):
            bad_reloc = copy.deepcopy(rec)
            bad_reloc['elf_checks'][reloc_key] = 1
            with self.assertRaises(ValueError):
                report.report(artifact_receipt=bad_reloc)
            missing_reloc = copy.deepcopy(rec)
            del missing_reloc['elf_checks'][reloc_key]
            with self.assertRaises(ValueError):
                report.report(artifact_receipt=missing_reloc)

    def test_stale_tree_or_dirty_driver(self):
        real = report.git
        for operation in ['ls-tree', 'diff', 'ls-files']:
            def changed(cmd, *args):
                return b'changed' if cmd == operation else real(cmd, *args)
            with self.subTest(operation=operation), patch.object(report, 'git', changed):
                with self.assertRaises(ValueError):
                    report.report()

    def test_harness_has_exact_input_prefix(self):
        program = subprocess.check_output([sys.executable, '-B', report.ROOT / 'verification/continuity/slice.py'])
        self.assertTrue(program.startswith((report.ROOT / report.SIP).read_bytes()))
        self.assertEqual(hashlib.sha256(program).hexdigest(), report.report()['program_sha256'])

    def test_wrong_entry_rejected_by_inventory(self):
        with patch.object(report, 'HARNESS', report.HARNESS.replace(b'sipRoundV1', b'sipRoundV0')):
            with self.assertRaisesRegex(ValueError, 'changed harness'):
                report.report()

    def test_external_execution_inherits_both_link_inputs(self):
        nodes = report.report()['boundaries']
        self.assertIsNone(nodes['run']['implementation'])
        self.assertEqual(set(nodes['run']['trust_dependencies']), set(report.TRUST))
        self.assertTrue({'runtime', 'abi', 'toolchain'} <= set(nodes['stock']['trust_dependencies']))

    def test_every_dependency_required(self):
        data = report.report()
        for key, node in data['boundaries'].items():
            for parent in node['upstream']:
                with self.subTest(key=key, parent=parent), patch.dict(node, upstream=[
                        p for p in node['upstream'] if p != parent]):
                    with self.assertRaisesRegex(ValueError, 'changed production dependencies'):
                        report.validate(data)
        del data['boundaries']['stock']
        with self.assertRaises(ValueError):
            report.validate(data)

    def test_unauthenticated_promotion_rejected(self):
        data = report.report()
        for claim in [dict(slice_level='L4'), dict(observed=True), dict(discharged=['proved']), dict(risk='none')]:
            with self.subTest(claim=claim), patch.dict(data['boundaries']['object'], claim):
                with self.assertRaises(ValueError):
                    report.validate(data)
        data['certified_paths'].append({'id': 'forged', 'boundaries': ['opt']})
        with self.assertRaises(ValueError):
            report.validate(data)

    def test_link_variants_and_gap_ledger(self):
        out = report.report()
        plans = out['link_plans']
        self.assertEqual([p['link_inputs'] for p in plans], [
            ['driver_main.o', 'stock.o'], ['stock.o'],
            ['driver_main.o', 'lnir.o', 'stock.o'], ['lnir.o', 'stock.o']])
        for plan in plans[:2]:
            self.assertEqual(plan['route'], 'stock-only')
            self.assertIn('object', plan['skipped'])
        self.assertEqual(len(out['proof_gap_ledger']), 4)
        heap = next(g for g in out['proof_gap_ledger'] if g['id'] == 'gap-boxed-shim-interproc-bytemem')
        self.assertEqual((heap['current_level'], heap['target_level']), ('L2', 'L3'))
        self.assertIn('libleanshared', heap['summary'])
        self.assertIn('lean_del_object', heap['closure_criteria'])
        for gap in out['proof_gap_ledger']:
            self.assertIn(gap['severity'], ('critical', 'high'))
            self.assertTrue(gap['closure_criteria'])

    def test_trusted_files_are_named(self):
        text = report.trusted_document()
        sources = report.lean_sources()
        report.check_trusted_files(text, sources)
        self.assertLessEqual(len(report.TRUSTED_FILES), report.TRUST_RATCHET['max_trusted_file_entries'])
        entry = '`LeanNative/Driver/BuildExe.lean`,'
        fixture = 'LeanNative/Tests/AxiomConeTests.lean'
        self.assertEqual(text.count(entry), 1)
        self.assertIn(f'`{fixture}`,', text.split('\n## Not trusted\n', 1)[1])
        extra = '`LeanNative/Driver/Extra.lean`, 10 lines\n'
        changed = {
            'added': text.replace('\n## Not trusted\n', f'\n{extra}\n## Not trusted\n'),
            'swapped': text.replace(entry, '`LeanNative/Driver/Extra.lean`,'),
            'removed': text.replace(entry, 'BuildExe.lean,'),
            'called not trusted': text + '\n' + extra,
        }
        with_extra = {**sources, 'LeanNative/Driver/Extra.lean': ''}
        for name, bad in changed.items():
            with self.subTest(change=name), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                report.check_trusted_files(bad, with_extra)
        # Spellings that the lint also reads as an entry must not hide one from the count, whatever the text digest is.
        for line in (' `lakefile.lean`, 119 lines', '\t`lakefile.lean`, 119 lines', '`lakefile.lean`, 119',
                     '`lakefile.lean`,  119 lines', '`lakefile.lean`, 119 lines of code', '`a`b.lean`, 1 lines',
                     '`lakefile.lean`, \uff11\uff11\uff19 lines', '`lakefile.lean`, 11\u0669 lines'):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'write the entry as'):
                report.trusted_entries(f'{text}\n{line}\n')
        # An entry cannot stand on both sides, or twice.
        for line in ('`runtime/lean_native_rt.c`, 556 lines', f'`{fixture}`, 265 lines'):
            for bad in (text.replace('\n## Not trusted\n', f'\n{line}\n\n## Not trusted\n'), f'{text}\n{line}\n'):
                with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'not the reviewed list'):
                    report.check_trusted_files(bad, sources)
        # Any other change of the text needs a new digest: every wording, name and place, on both sides.
        name = 'LeanNative/Backend/RuntimeAbi.lean'
        for line in (f'- `{name}` (204 SLOC)', f'`{name}`: LOC 204', f'`{name}`,\n204 lines', f'**`{name}`**, *204* lines',
                     '`extra_shim.o`', 'runtime/Makefile', 'NewBackend.zig', 'The checker in Spec is also trusted.', ' '):
            for bad in (text.replace('\n## Not trusted\n', f'\n{line}\n\n## Not trusted\n'), f'{text}\n{line}\n'):
                with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'text of TRUSTED.md changed'):
                    report.check_trusted_files(bad, sources)
        # The lint ends a line only at a line feed, so a carriage return can hide the next entry from it. Read from a file.
        ingest = '\n\n`LeanNative/IR/LCNFIngest.lean`, '
        self.assertEqual(text.count(ingest), 1)
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            for end in ('\r\r', '\r\n\r\n', '\n\r', '\r\n'):
                (Path(tmp) / 'TRUSTED.md').write_bytes(text.replace(ingest, end + ingest[2:]).encode())
                with self.subTest(end=end), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                    report.check_trusted_files(report.trusted_document(), sources)
        moved = text.replace('\n## Not trusted\n', '\n').replace('\n## Compiler CLI driver\n', '\n## Not trusted\n')
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(moved, sources)
        # The digest leaves the line count of an entry out; it must be the count of the file, written plainly.
        size = (report.ROOT / entry.strip('`,')).read_bytes().count(b'\n')
        self.assertIn(f'{entry} {size} lines\n', text)
        for count in (f'{size + 1}', f'0{size}', '0'):
            bad = text.replace(f'{entry} {size} lines\n', f'{entry} {count} lines\n')
            self.assertEqual(report.trusted_text_digest(bad), report.TRUSTED_TEXT)
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, f'BuildExe.lean has {size} lines'):
                report.check_trusted_files(bad, sources)
        with self.assertRaisesRegex(ValueError, 'text of TRUSTED.md changed'):
            report.check_trusted_files(text.replace('Exports 165 ', 'Exports 166 '), sources)
        # A fixture that production reaches, directly or through a test module, is not a fixture.
        for via in ('LeanNative.Tests.AxiomConeTests', 'LeanNativeTests'):
            root, _, tail = via.partition('.')
            quoted = f'«{root}»' + (tail and f'.{tail}')
            for line in (f'import {via}', f'public meta import all {via}', f'import /- a -/ {via}',
                         f'/- a /- b -/ -/ import\n  {via}-- c', f'import LeanNative.Spec import {via}',
                         f'/- a --/ import {via}', f'-- /-\nimport {via}',
                         f'/- --/-- /-\nimport {via}', f'/- ---/ import {via}', f'/--/ -/ import {via}',
                         f'import {via}#guard true', f'import {via}@[simp] theorem t : 1 = 1 := rfl',
                         'import ' + '.'.join(f'«{part}»' for part in via.split('.')),
                         f'import{quoted}', f'import all{quoted}',
                         f'import «LeanNative».Spec import {via}'):
                for rel in ('LeanNative.lean', 'LeanNativeProofs.lean', 'benchmarks/Wave3Dogfood/AuditJsonTape.lean'):
                    bad = {**sources, rel: f'{line}\n{sources[rel]}'}
                    with self.subTest(file=rel, line=line), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                        report.check_trusted_files(text, bad)
        # A library can also have a module that nothing imports. Only the reviewed lakefile.lean says which.
        lake = sources['lakefile.lean']
        for old, new in (('.one `LeanNativeProofs,', '.one `LeanNativeProofs, .one `LeanNative.Tests.AxiomConeTests,'),
                         ('.submodules `LeanNative.Proofs\n', '.submodules `LeanNative\n')):
            self.assertIn(old, lake)
            with self.subTest(glob=new), self.assertRaisesRegex(ValueError, 'lakefile.lean changed'):
                report.check_trusted_files(text, {**sources, 'lakefile.lean': lake.replace(old, new)})
        # Other line ends are a change too. Read from a file.
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            report.git('init', '-q')
            for end in ('\r\n', '\r'):
                (Path(tmp) / 'lakefile.lean').write_bytes(lake.replace('\n', end).encode())
                report.git('add', '.')
                with self.subTest(end=end), self.assertRaisesRegex(ValueError, 'lakefile.lean changed'):
                    report.check_trusted_files(text, {**sources, **report.lean_sources()})
        # Files in hidden folders are read too.
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            rel = '.github/é/Check.lean'
            (Path(tmp) / rel).parent.mkdir(parents=True)
            (Path(tmp) / rel).write_text('import LeanNative.Tests.AxiomConeTests\n', encoding='utf-8')
            report.git('init', '-q')
            report.git('add', '.')
            hidden = report.lean_sources()
        self.assertEqual(list(hidden), [rel])
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(text, {**sources, **hidden})
        bad = {**sources, 'LeanNative.lean': f'import G10Pool\n{sources["LeanNative.lean"]}'}
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(text, bad)
        for line in (f'-- import {fixture}', '/- /- -/ import LeanNativeTests -/', '/-- import LeanNativeTests -/'):
            with self.subTest(comment=line):
                report.check_trusted_files(text, {**sources, 'LeanNative.lean': f'{line}\n{sources["LeanNative.lean"]}'})

    def test_trust_ratchet_blocks_growth(self):
        self.assertEqual(report.TRUST_RATCHET, {
            'max_bv_decide_theorems': 0,
            'max_trusted_sections': 3,
            'max_trusted_subsections': 5,
            'max_trusted_file_entries': 6,
            'max_open_gaps': 4,
        })
        counts = report.trust_ratchet_counts()
        self.assertEqual(counts['bv_decide_theorems'], 0)
        self.assertEqual(counts['trusted_sections'], report.TRUST_RATCHET['max_trusted_sections'])
        # Exact, not "at most": a new trusted entry must change these numbers even while it is under the limit.
        self.assertEqual(counts['trusted_subsections'], 3)
        self.assertEqual(counts['trusted_file_entries'], len(report.TRUSTED_FILES))
        self.assertEqual(counts['open_gaps'], report.TRUST_RATCHET['max_open_gaps'])
        data = report.report()
        report.validate(data)
        for metric in ('bv_decide_theorems', 'trusted_sections', 'trusted_subsections',
                       'trusted_file_entries', 'open_gaps'):
            bad = dict(counts, **{metric: report.TRUST_RATCHET[f'max_{metric}'] + 1})
            with self.subTest(metric=metric), patch.object(report, 'trust_ratchet_counts', return_value=bad):
                with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                    report.validate(data)
        more_gaps = copy.deepcopy(data)
        more_gaps['proof_gap_ledger'].append(dict(data['proof_gap_ledger'][0], id='gap-extra'))
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.validate(more_gaps)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            for rel in (*report.BV_DECIDE_FORBIDDEN_FILES, 'TRUSTED.md'):
                dst = tmp_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text((report.ROOT / rel).read_text(encoding='utf-8'), encoding='utf-8')
            for rel, snippet in (
                ('LeanNative/Proofs/AxiomAudit.lean', '\ndef bvDecideTheorems : List Name := [``foo]\n'),
                ('LeanNative/Proofs/AxiomCone.lean', '\n-- re-admit _native.bv_decide.ax_1\n'),
                ('turbo-lean.toml', '\nallow = ["*._native.bv_decide.ax_*"]\n'),
            ):
                orig = (tmp_root / rel).read_text(encoding='utf-8')
                try:
                    (tmp_root / rel).write_text(orig + snippet, encoding='utf-8')
                    with patch.object(report, 'ROOT', tmp_root):
                        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                            report.validate(data)
                finally:
                    (tmp_root / rel).write_text(orig, encoding='utf-8')


if __name__ == '__main__':
    unittest.main()
