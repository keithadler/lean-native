# Suite for amendment A6

438 rows (304 before): 134 added, 5 changed. No gate was seen or run against it. One derivation line per new or
changed row is at the end of `suite/replace-gate/EVIDENCE.md`.

## Changed rows (A6.8 with A4.5: one open, one code)

- swap_base_after_first_open, _after_second_open, _in_place, _in_place_second_close: BASE|KERNEL -> KERNEL
- swap_base_before_first_open: BASE|KERNEL -> BASE

## New rows (each refusal has an accepted twin)

| Item | Rows | Code | Derivation |
|---|---|---|---|
| 1 | moved_{rec,rec_1,ctor,mutual_type}[_unreached], moved_rec_used_by_f | KERNEL | A6.1: stored only by another module counts as missing |
| 2 | missing_rec_through_fn, missing_through_thm_other_fn, missing_fn | MISSING | A6.2; their ~complete forms: SHAPE |
| 2 | order_MISSING_fn_before_{AXIOM,UNSAFE,SHADOW} | MISSING | A6.2 order |
| 3 | ok_module_*, ok_thm_module_space | ACCEPTED | A6.3: blanks allowed inside «» |
| 3 | modname_* (16: unquoted blank, inner quote, empty, `/`, unclosed) | MODNAME | A6.3 |
| 4 | ok_unreached_{unsafe,partial}*, unsafe_def_reached~ok, partial_def_reached~ok | ACCEPTED | A6.4 |
| 4 | unsafe_def_reached, partial_def_reached | UNSAFE | A6.4 first bullet |
| 4 | safe_{def,theorem}_mentions_unsafe, safe_def_mentions_partial | KERNEL | A6.4 second bullet |
| 4 | implemented_by_unsafe / shadow_unsafe_in_two_modules | ATTR / SHADOW | A6.4 third bullet / A2 |
| 5 | ok_metadata_as_stock and twins | ACCEPTED | A6.5 |
| 5 | metadata_{number,name,string,syntax,key,extra_entry,rule,stock_flag} | KERNEL | A6.5, A5.3 |
| 6 | part_dangling.{olean.server,olean.private,ir,ir.sig}, _beside_quoted, part_entry_{link_loop,directory} | PARTS | A6.6 |
| 7 | path_twice_other_module / _second_digest | IMPORT / DIGEST | A6.7, step 1 order |
| 7 | path_twice_same_module_{renamed,in_place} / _second_digest_{renamed,in_place} | MODNAME / DIGEST | A6.7, file changes after first open |

## Unclear or left out (no row, nothing guessed)

1. A safe constant that mentions the opaque constant of a `partial def`: is that constant "partial" (A6.4)?
2. A module name component that is only blanks; blanks other than the space in «».
3. Metadata syntax values that differ only in source positions.
4. Two rows that reach one file under different spellings of the path (A6.7 says "the same path").
5. A lone part other than `.olean` named with nothing beside it (silent before A6, still).

## Limits

- Item 1: all four parts could be built (rec, rec_1, constructor, second type of a mutual block).
- Item 7: the change is triggered by the gate's own first open, so a correct gate gets one answer every time. A
  gate that reads twice is caught only if the change lands between its two reads; it can slip through.
- Item 2: the accepted twin of the MISSING rows also names `f`, because the request with `g` can only be `SHAPE`.
- The five swap_base_* rows: a gate that reads a base file early fails some of the five, not always all.
- No fake gate breaks A6.2, A6.3, A6.4, A6.5 or A6.7. Those rows rest on stock-Lean evidence only.
- Fake gates for A6.1 (block-anywhere) and A6.6 (parts-follow) are added.
- The fake gates that read a path twice now wait 0.3 s before the second read. That is in the fakes, not a retry
  in the suite.

## What ran (Lean 4.36.0, no gate)

- `evidence.sh`: 438 fixtures, 0 not shown. Twins load and pass `leanchecker`; damaged files are compared with them.
- `selfcheck.sh`: exit 0. Judge tests 38/0. accept-all 0/438, refuse-all 0/438, refuse-fixed 41/438, missing gate
  0/438. `--only` without a match exits 2.
- swapcheck: the copying gate passes all 20; the 7 gates that open a file twice and the hard-link gate fail their rows.
- envcheck: ignoring the panic variable additionally fails exactly the four panic_env_* rows.
- rulecheck: rules gate 82/82; 16 broken variants each fail exactly their listed rows.
