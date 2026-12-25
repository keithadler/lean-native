# Replacement-gate suite, amendment A6

Base: the A5 suite (304 rows). Now 438 rows: 134 added, 5 changed. The judge is unchanged. The gate's code was
not seen and no row was run against it. One derivation line per new or changed row: `EVIDENCE.md`, last section.

## Changed rows (A6.8, A4.5)

| Rows | Before | Now |
|---|---|---|
| swap_base_after_first_open, _after_second_open, _in_place, _in_place_second_close | BASE or KERNEL | KERNEL |
| swap_base_before_first_open | BASE or KERNEL | BASE |

`suite.py` refuses to run an `expected.tsv` with two codes in a row.

## Added rows

| Rows | A6 point |
|---|---|
| moved_* | 1: recursor, `rec_1`, constructor, second mutual type stored by another module; reached and not |
| missing_rec_through_fn, missing_through_thm_other_fn, missing_fn, order_MISSING_fn_before_* | 2 |
| ok_module_*, ok_thm_module_space, modname_* | 3 |
| unsafe_def_reached, partial_def_reached, ok_unreached_{unsafe,partial}*, safe_*, implemented_by_unsafe, shadow_unsafe_* | 4 |
| ok_metadata_as_stock, metadata_* | 5 |
| part_dangling*, part_entry_* | 6 |
| path_twice_* | 7 |

## Fake gates

`naive_gate.py` now waits before a second read, reads a path listed twice once, and holds A6.1 and A6.6 with one
broken variant each (block-anywhere, parts-follow). `swapcheck.sh` requires every gate that opens a file twice
to fail rows, the three that read a base file early included.
