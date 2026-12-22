import LeanNative.Rewrite.Keystream

/-!
# Printing word programs as C

Trusted: that the printed C computes the definitions it is printed from. Each function names its
reference definition. The C relies on `runtime/ln_kernel.h`.
-/

namespace LeanNative.Rewrite.Emit
open Word

def opC (a b : String) : Op → String
  | .add => s!"{a} + {b}"
  | .sub => s!"{a} - {b}"
  | .mul => s!"{a} * {b}"
  | .and => s!"{a} & {b}"
  | .or => s!"{a} | {b}"
  | .xor => s!"{a} ^ {b}"
  | .shl => s!"{a} << ({b} & 31)"
  | .shr => s!"{a} >> ({b} & 31)"

/-- `Prog.evalLanes`: one statement per instruction. Returns the statements and the output names. -/
def progC (ty pre : String) (p : Prog) (inputs : List String) : String × List String := Id.run do
  let mut env := inputs
  let mut out := ""
  let mut k := 0
  for i in p.code do
    let x := s!"{pre}{k}"
    let rhs := match i with
      | .const c => if ty == "u32" then s!"{c.toNat}u" else s!"({ty})\{0} + {c.toNat}u"
      | .bin op a b => opC (env.getD a "0") (env.getD b "0") op
    out := out ++ s!"    const {ty} {x} = {rhs};\n"
    env := x :: env
    k := k + 1
  return (out, p.outs.map fun o => env.getD o "0")

/-- `Keystream.xorBytes K args msg`, 16 blocks at a time, on all threads. Consumes `msg` and
reuses it for the result when it is not shared. -/
def keystreamC (sym : String) (K : Keystream) (nargs : Nat) : String :=
  let w := K.fin.outs.length
  let sz := K.size
  let sw := K.init.outs.length
  let args := (List.range nargs).map (s!"a{·}")
  let state := (List.range sw).map (s!"s{·}")
  let x := "ctr" :: args
  let (ci, oi) := progC "u32x16" "i" K.init x
  let (cb, ob) := progC "u32x16" "r" K.body (state ++ x)
  let (cf, of) := progC "u32x16" "f" K.fin (state ++ x)
  let decl := String.join ((state.zip oi).map fun (s, o) => s!"    u32x16 {s} = {o};\n")
  -- outputs may name earlier states, so go through temporaries
  let next := String.join (((List.range sw).zip ob).map fun (j, o) => s!"        const u32x16 n{j} = {o};\n")
    ++ String.join ((state.zip (List.range sw)).map fun (s, j) => s!"        {s} = n{j};\n")
  let outs := String.join (((List.range w).zip of).map fun (j, o) => s!"    v[{j}] = {o};\n")
  s!"
// Keystream.wordsLanes 16, then xor (Keystream.xorBytes)
struct {sym}_ctx \{ const u8 *in; u8 *out; u64 blocks; u32 a[{nargs + 1}]; };
static void {sym}_lanes(const struct {sym}_ctx *c, u64 b, u32x16 *v) \{
    const u32x16 ctr = (u32)b + (u32x16)\{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
" ++ String.join (args.zip (List.range nargs) |>.map fun (a, j) => s!"    const u32x16 {a} = c->a[{j}] + (u32x16)\{0};\n")
  ++ ci ++ decl ++ s!"    for (u64 n = 0; n < {K.rounds}; n++) \{\n" ++ cb ++ next ++ "    }\n" ++ cf ++ outs ++ s!"}
static void {sym}_task(void *p, u64 t) \{
    const struct {sym}_ctx *c = p; u32x16 v[{w}];
    u64 b = t * 256, end = b + 256 < c->blocks ? b + 256 : c->blocks;
    for (; b < end; b += 16) \{
        {sym}_lanes(c, b, v);
        if (end - b >= 16) ln_xor_lanes(c->in + {sz} * b, c->out + {sz} * b, v, {w});
        else \{
            u8 x[{16 * sz}] = \{0}, y[{16 * sz}];
            memcpy(x, c->in + {sz} * b, {sz} * (end - b)); ln_xor_lanes(x, y, v, {w}); memcpy(c->out + {sz} * b, y, {sz} * (end - b));
        }
    }
}
LEAN_EXPORT lean_object *{sym}(" ++ String.join (args.map (s!"u32 {·}, ")) ++ s!"lean_object *msg) \{
    u64 blocks = lean_sarray_size(msg) / {sz};
    lean_object *out = lean_is_exclusive(msg) ? msg : lean_alloc_sarray(1, blocks * {sz}, blocks * {sz});
    struct {sym}_ctx c = \{lean_sarray_cptr(msg), lean_sarray_cptr(out), blocks, \{" ++ String.join (args.map (s!"{·}, ")) ++ s!"0}};
    ln_for((blocks + 255) / 256, {sym}_task, &c);
    if (out == msg) lean_sarray_set_size(out, blocks * {sz}); else lean_dec(msg);
    return out;
}
"

end LeanNative.Rewrite.Emit
