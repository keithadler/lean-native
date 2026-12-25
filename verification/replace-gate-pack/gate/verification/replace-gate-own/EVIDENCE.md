# The gate author's own cases

Not the suite: that is `../replace-gate`, unchanged. These cases come from the author of `Gate.lean`, so they show
what the gate does but do not judge it. The count is separate and is never added to the suite's.
Run `run.sh`, `evidence.sh`, `selfcheck.sh` (arguments in their first lines). `name~ok` is the twin of `name`.

51 cases:
- 24 new (12 pairs, asked for by A1 and A2): shadow_unchanged_copy, shadow_bogus_proof, shadow_two_user_modules,
  forged_word_def/ctor/type, flag_is_module, table_leaves_exchanged, constNames_other_name, constNames_other_length,
  csimp_on_base_constant, builtin_init_on_f.
- 27 rebuilt (13 pairs and order_KERNEL_before_ATTR): the suite's cases that conflict with an amendment, under the
  suite's names, with the fixture built as A2 asks: planted_wrong_k, planted_swapped_args, shadow_denote_lies,
  shadow_denote_same_meaning, shadow_init_constant, module_named_* (6), k_free_variable_planted, k_metadata_planted.

## What stock Lean shows (`evidence.sh`)

| Cases | Check and result |
|---|---|
| planted_wrong_k, planted_swapped_args, k_free_variable_planted, order_KERNEL_before_ATTR | `leanchecker Thm` refuses `t` |
| shadow_denote_* | `K.denote` differs from the one in `Kernel.olean`; in the twin every name lies under `My.Copy` |
| shadow_init_constant, shadow_unchanged_copy, shadow_two_user_modules | import: `environment already contains ...` |
| shadow_bogus_proof | the proof of `Nat.add_comm` in `X` is `True.intro`, and `leanchecker X` passes |
| forged_word_def/ctor/type | `leanchecker --fresh Thm` accepts `boom : False` and `t`; a walk over all constants finds standard axioms only; `f 5 3` is 2, `K.denote k 5 3` is 8 |
| module_named_* | the name is in the table and in the imports of `Thm` |
| flag_is_module; constNames_* | read back from the module data |
| table_leaves_exchanged | bytes 80 to 87 of the file listed as `F` do not fit the name `F` |
| k_metadata_planted | the stored statement has the right shape, `k` holds mdata |
| csimp_on_base_constant, builtin_init_on_f | theorem says 2 (5), the program prints 663 (703); `builtin_init` as a built executable |
| twins | `leanchecker` passes, `k` is constructors and raw literals only, standard axioms only |

## Forged words

One bit is cleared: "contains a universe parameter" (bit 43) in one node. The parameter there is then never
replaced. `Plant.lean forge` clears it in the value of a definition, in the field type of a constructor, or
in the type of an inductive type, and turns one axiom of the module into a theorem that only this bit makes
acceptable. `#print axioms` is no evidence here: it reads a list stored before the planting.
A forged **recursor** has no case: `replay` never hands a stored recursor to the kernel. The kernel builds its
own from the inductive type, and the stored one is only compared with it.

## Twins that differ in more than one token

shadow_denote_*, shadow_unchanged_copy (renamed namespace, theorem about the base `K.denote`), shadow_bogus_proof
(name and proof), forged_word_* (without the constants that need the false word, and with a true equation),
module_named_* (the refused module is compiled under its reserved name in a folder of its own, because on the
search path it would hide the base). order_KERNEL_before_ATTR has no twin.
