# Entry-to-Return Joined61 (Lane A)

**Base:** `lfglabs-dev/lean-native` `origin/main` at `dcfe544c380aaedbf3b5b1a58c6fe8c7c63a61d9` (originally replayed on `854867b9e9ff3d52f8540d691e843a9bfea72784`).

**Covered files:** `LeanNative/EntryToReturn/Joined61Spec.lean` (model and statements),
`LeanNative/EntryToReturn/Joined61Proofs.lean` (kernel proofs), root module
`LeanNative/EntryToReturn.lean`, and the opt-in `LeanNativeEntryToReturn` library in `lakefile.lean`.

**Provenance:** the promoted spec differs from the independently replayed campaign source
(SHA256 `b56f557e4056ea11a9d8edf1c35ace81bfcc3c4321d994bc78611f380134f4c4`) by exactly one line:
`PrivateReversible` now states `failed.log = initial.log` instead of `False`, making the
`¬ StockAllowed` rejection clause of `FailureProp` nontrivial (while `StockAllowed → PrivateReversible`
remains true by definition). The promoted proofs file
differs from its campaign source
(SHA256 `7168df068dc1d252bbc59d54fa7e5020840acd6234f621245aec0a444581cc26`) by the import line
(`import Joined61Spec` became `import LeanNative.EntryToReturn.Joined61Spec`), by five helper
declarations (`consOk`, `nilOk`, `condOk`, `logs_grow`, `path_log`) moved above `FailureSite`, by
the repaired `failure_of_site` and `late_proved` scripts, and by the inlining of four audit-trivial
helpers (`Path.ends`, `terminal_unique`, `Seg.done`, `app_eq`) at their call sites. All 18
`*_proved` theorem headers remain unchanged, while `failure_proved`, `late_proved`, and
`freeze_prop_proved` now discharge the strengthened `FailureProp` obligation; no axiom, `sorry` or
linter option was introduced.
Independent replay receipt:
`artifacts/roadmap-dec19/campaign/lanea-independent-replay-receipt.md`.

## Scope

Compositional entry-to-return proof over the `Joined61` model (campaign milestone label, input-dependent schedule): a restricted
x86-64 interpreter (`step`, `scalarFall`, `decodeEdge`) run over one pinned 376-byte text image
(`code`) with 108 independently listed instructions (`listing`), 24 control-flow edges (`edges`),
four PLT stubs at 512, 560, 576 and 592, and four relocation slots at 0x4b00, 0x4b18, 0x4b20 and
0x4b28. The composition runs from entry at PC 0 through the heap prefix loop at PC 32, the scalar
body at PC 182 to 351, and the epilogue to the `RET` at PC 361
(`returnPCs = [353,356,357,359,361]`).

* **Explicit ownership:** `Own`, `Fresh`, `release`, `Cell`, `Store` and `MemoryInv` pin refcount
  header bytes, 8-byte alignment, payload bounds, extent disjointness, and the separation of stack,
  text and caller regions.
* **Execution traces:** `Path`, `Ends` and `Reaches` over `step`, `Routes n rc` (exact source-PC
  schedule through the `RET`) and `T n (context e s)` (exact call and store event log).
* **Machine byte correspondence:** `TilingProp` and `EdgeProp` tie the interpreter to the image:
  code length 376, exact listing tiling, exact per-instruction slices, `decodeEdge` agreement on
  every listed PC and on every edge, and a unique covering instruction for each of the 376 bytes.
* **Runtime assumptions:** `RuntimeLaws`, `Permitted`, `ABI`, `SuccessLaw`, `Initial` and
  `AdequateAlloc` are hypotheses of the universal statements, not conclusions.
* **Mutation, swap, branch and checker controls:** `MutationProp = BindingProp and SwapProp and
  RelocationProp and ByteMutationProp and BranchProp and CheckerKillProp` covers the identity,
  binding and typed-domain checks, symbol swap, relocation and stub-field swap, exhaustive rel32
  byte mutation at the five call PCs 40, 57, 87, 114 and 369, PC 47 branch inversion, and the log
  and handoff checker kills.

## Boundary

### Kernel-proved (L2 over the modeled entry-to-return composition, 18 theorems)

| Theorem | Statement |
| :--- | :--- |
| `tiling_proved` | `TilingProp` |
| `edge_proved` | `EdgeProp` |
| `unsupported_proved` | `UnsupportedProp` |
| `excluded_proved` | `ExcludedProp` |
| `relocation_proved` | `RelocationProp` |
| `binding_proved` | `BindingProp` |
| `scalar_proved` | `ScalarLaw` (no runtime premise) |
| `progress_proved` | `ProgressProp` |
| `joined_proved` | `JoinedCountdownProp` |
| `failure_proved` | `FailureProp` |
| `late_proved` | `LateFailureWitness` |
| `witnesses_proved` | `Witnesses` |
| `byte_proved` | `ByteMutationProp` |
| `swap_proved` | `SwapProp` |
| `branch_proved` | `BranchProp` |
| `checker_proved` | `CheckerKillProp` |
| `mutation_proved` | `MutationProp` |
| `freeze_prop_proved` | `FreezeProp` (all ten conjuncts) |

Kernel dependency audit (32 in-file `#print axioms` lines): `tiling_proved` depends on nothing;
`excluded_proved` depends on `[propext, Quot.sound]`; the remaining sixteen depend on
`[propext, Classical.choice, Quot.sound]`. Nothing else appears. The 76 `decide +kernel` calls are
kernel reduction, and the 15 namespace blocks set only `maxHeartbeats 8000000` and
`maxRecDepth 8192`; no linter is disabled.

### External to the proof (not claimed)

* ELF extraction of the 376 bytes, the loader, the real allocator and the physical bignum layout.
* The runtime hypotheses themselves: `RuntimeLaws e d` (external ABI plus the `SuccessLaw` frames),
  `Initial d frame n s` and `AdequateAlloc e s`. `MemoryInv` models tracked regions only, so a real
  callee writing below `d.sp - 32` and allocator metadata writes are outside the model.
* Real ISA behaviour beyond the model: only the live flags are modeled, a call or return through a
  resolved stub is atomic, and the dead ranges PC 134 to 155 and PC 362 to 375 answer `.unsupported`.
* Universal arrival at entry, and termination beyond the modeled `Ends ... (.returned ...)` witness.
* Any claim about physical linked execution, or about the `LeanNative` compiler pipeline: this
  library imports only `Std` and its own spec, and no `LeanNative` module imports it.
* `StockAllowed` and `PrivateReversible` are model definitions, not external claims:
  `PrivateReversible initial failed := failed.log = initial.log` and
  `StockAllowed s u := PrivateReversible s u`. `FailureProp` proves `¬ StockAllowed s u` for the
  failed state (the failure appends an event to the log), together with
  `StockAllowed s u → PrivateReversible s u`, which holds by the definition of `StockAllowed`.

## Reproduction

```
LEAN_NUM_THREADS=1 lake build LeanNativeEntryToReturn
LEAN_PATH=$PWD/.lake/build/lib/lean:$(lean --print-libdir) leanchecker --verbose LeanNative.EntryToReturn.Joined61Spec
LEAN_PATH=$PWD/.lake/build/lib/lean:$(lean --print-libdir) leanchecker --verbose LeanNative.EntryToReturn.Joined61Proofs
```

The target carries `leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]`, so any
warning fails the build. Measured on Lean 4.36.0 with `LEAN_NUM_THREADS=1`: spec 1.9 s, proofs
123 s, root module 0.3 s, 2m06s wall, exit 0, zero warnings; `leanchecker --verbose` exits 0 on
both modules. `turbo-lean audit-spec --config turbo-lean.toml` on the two files reports 144 of 144
specifications tight, with no vacuous, trivial, stub or shadowed declaration.
