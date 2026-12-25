import LeanNative.Roadmap.Replace.Kernel
import Lean.Expr

/-!
# `K` as a kernel term (step 1)

`encode k` is the closed term Lean stores for `K.mk …` written with constructors and raw `Nat`
literals only. `decode` accepts exactly the image of `encode`. Both use constructor patterns and
never `Expr`'s `==`, which is opaque to the kernel.
-/

namespace LeanNative.Replace
open Lean (Name Level Expr)

/-- `LeanNative.Replace.<t>` -/
def tyName (t : String) : Name :=
  .str (.str (.str .anonymous "LeanNative") "Replace") t

/-- The constant `LeanNative.Replace.<t>.<c>`, without universe levels. -/
def ctor (t c : String) : Expr := .const (.str (tyName t) c) []

/-- `List.<c>.{0} Ty` -/
def listCtor (c : String) : Expr :=
  .app (.const (.str (.str .anonymous "List") c) [.zero]) (.const (tyName "Ty") [])

/-- A raw literal, no `OfNat`. -/
def encNat (n : Nat) : Expr := .lit (.natVal n)

def encTy : Ty → Expr
  | .u64 => ctor "Ty" "u64"
  | .arr64 => ctor "Ty" "arr64"

def encTys : List Ty → Expr
  | [] => listCtor "nil"
  | t :: ts => .app (.app (listCtor "cons") (encTy t)) (encTys ts)

def encOp : Op → Expr
  | .add => ctor "Op" "add"
  | .sub => ctor "Op" "sub"
  | .mul => ctor "Op" "mul"
  | .div => ctor "Op" "div"
  | .mod => ctor "Op" "mod"
  | .and => ctor "Op" "and"
  | .or => ctor "Op" "or"
  | .xor => ctor "Op" "xor"

def encCmp : Cmp → Expr
  | .eq => ctor "Cmp" "eq"
  | .lt => ctor "Cmp" "lt"
  | .le => ctor "Cmp" "le"

def encExp : Exp → Expr
  | .lit n => .app (ctor "Exp" "lit") (encNat n)
  | .param i => .app (ctor "Exp" "param") (encNat i)
  | .idx => ctor "Exp" "idx"
  | .acc => ctor "Exp" "acc"
  | .bin op a b => .app (.app (.app (ctor "Exp" "bin") (encOp op)) (encExp a)) (encExp b)
  | .ite c a b t e =>
      .app (.app (.app (.app (.app (ctor "Exp" "ite") (encCmp c)) (encExp a)) (encExp b))
        (encExp t)) (encExp e)
  | .size p => .app (ctor "Exp" "size") (encNat p)
  | .read p i => .app (.app (ctor "Exp" "read") (encNat p)) (encExp i)

def encode (k : K) : Expr :=
  .app (.app (.app (.app (.app (ctor "K" "mk") (encTys k.params)) (encExp k.count))
    (encExp k.init)) (encExp k.step)) (encExp k.result)

/-- The string `c` if the term is the constant `LeanNative.Replace.<t>.<c>` without levels. -/
def asCtor (t : String) : Expr → Option String
  | .const (.str (.str (.str (.str .anonymous a) b) t') c) [] =>
      if a = "LeanNative" ∧ b = "Replace" ∧ t' = t then some c else none
  | _ => none

/-- The string `c` if the term is `List.<c>.{0} Ty`. -/
def asListCtor : Expr → Option String
  | .app (.const (.str (.str .anonymous a) c) [.zero])
      (.const (.str (.str (.str .anonymous l) r) t) []) =>
      if a = "List" ∧ l = "LeanNative" ∧ r = "Replace" ∧ t = "Ty" then some c else none
  | _ => none

def decNat : Expr → Option Nat
  | .lit (.natVal n) => some n
  | _ => none

def decTy (e : Expr) : Option Ty :=
  match asCtor "Ty" e with
  | some "u64" => some .u64
  | some "arr64" => some .arr64
  | _ => none

def decTys : Expr → Option (List Ty)
  | .app (.app f t) ts =>
      match asListCtor f, decTy t, decTys ts with
      | some "cons", some t, some ts => some (t :: ts)
      | _, _, _ => none
  | e =>
      match asListCtor e with
      | some "nil" => some []
      | _ => none
termination_by structural e => e

def decOp (e : Expr) : Option Op :=
  match asCtor "Op" e with
  | some "add" => some .add
  | some "sub" => some .sub
  | some "mul" => some .mul
  | some "div" => some .div
  | some "mod" => some .mod
  | some "and" => some .and
  | some "or" => some .or
  | some "xor" => some .xor
  | _ => none

def decCmp (e : Expr) : Option Cmp :=
  match asCtor "Cmp" e with
  | some "eq" => some .eq
  | some "lt" => some .lt
  | some "le" => some .le
  | _ => none

/-- The deepest pattern first: five arguments, three, two, one, none. -/
def decExp : Expr → Option Exp
  | .app (.app (.app (.app (.app f c) a) b) t) e =>
      match asCtor "Exp" f, decCmp c, decExp a, decExp b, decExp t, decExp e with
      | some "ite", some c, some a, some b, some t, some e => some (.ite c a b t e)
      | _, _, _, _, _, _ => none
  | .app (.app (.app f op) a) b =>
      match asCtor "Exp" f, decOp op, decExp a, decExp b with
      | some "bin", some op, some a, some b => some (.bin op a b)
      | _, _, _, _ => none
  | .app (.app f p) i =>
      match asCtor "Exp" f, decNat p, decExp i with
      | some "read", some p, some i => some (.read p i)
      | _, _, _ => none
  | .app f n =>
      match asCtor "Exp" f, decNat n with
      | some "lit", some n => some (.lit n)
      | some "param", some n => some (.param n)
      | some "size", some n => some (.size n)
      | _, _ => none
  | e =>
      match asCtor "Exp" e with
      | some "idx" => some .idx
      | some "acc" => some .acc
      | _ => none
termination_by structural e => e

def decode : Expr → Option K
  | .app (.app (.app (.app (.app f ps) c) i) s) r =>
      match asCtor "K" f, decTys ps, decExp c, decExp i, decExp s, decExp r with
      | some "mk", some ps, some c, some i, some s, some r => some ⟨ps, c, i, s, r⟩
      | _, _, _, _, _, _ => none
  | _ => none

/-! ### `decode` after `encode` -/

theorem asCtor_ctor (t c : String) : asCtor t (ctor t c) = some c := by
  simp [asCtor, ctor, tyName]

theorem asCtor_const (t c : String) : asCtor t (.const (.str (tyName t) c) []) = some c :=
  asCtor_ctor t c

theorem asListCtor_listCtor (c : String) : asListCtor (listCtor c) = some c := by
  simp [asListCtor, listCtor, tyName]

theorem decTy_encTy (t : Ty) : decTy (encTy t) = some t := by
  cases t <;> simp [decTy, encTy, asCtor_ctor]

theorem decOp_encOp (o : Op) : decOp (encOp o) = some o := by
  cases o <;> simp [decOp, encOp, asCtor_ctor]

theorem decCmp_encCmp (c : Cmp) : decCmp (encCmp c) = some c := by
  cases c <;> simp [decCmp, encCmp, asCtor_ctor]

theorem decTys_encTys (ts : List Ty) : decTys (encTys ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [decTys, encTys, asListCtor_listCtor, decTy_encTy, ih]

theorem decExp_encExp (e : Exp) : decExp (encExp e) = some e := by
  induction e with
  | idx => rfl
  | acc => rfl
  | lit n => rfl
  | param n => rfl
  | size n => rfl
  | bin op a b iha ihb =>
      simp only [encExp, ctor, decExp, asCtor_const, decOp_encOp, iha, ihb]
  | ite c a b t e iha ihb iht ihe =>
      simp only [encExp, decExp, asCtor_ctor, decCmp_encCmp, iha, ihb, iht, ihe]
  | read p i ih =>
      simp only [encExp, ctor, decExp, asCtor_const, decNat, encNat, ih]

theorem decode_encode (k : K) : decode (encode k) = some k := by
  simp only [encode, decode, asCtor_ctor, decTys_encTys, decExp_encExp]

/-! ### `encode` after `decode` -/

theorem ctor_of_asCtor {t c : String} {e : Expr} (h : asCtor t e = some c) : ctor t c = e := by
  unfold asCtor at h
  split at h
  · split at h
    · rename_i hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      cases h
      rfl
    · cases h
  · cases h

theorem listCtor_of_asListCtor {c : String} {e : Expr} (h : asListCtor e = some c) :
    listCtor c = e := by
  unfold asListCtor at h
  split at h
  · split at h
    · rename_i hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      cases h
      rfl
    · cases h
  · cases h

theorem encNat_of_decNat {e : Expr} {n : Nat} (h : decNat e = some n) : encNat n = e := by
  unfold decNat at h
  split at h
  · cases h; rfl
  · cases h

theorem encTy_of_decTy {e : Expr} {t : Ty} (h : decTy e = some t) : encTy t = e := by
  unfold decTy at h
  split at h <;> cases h <;> exact ctor_of_asCtor ‹_›

theorem encOp_of_decOp {e : Expr} {o : Op} (h : decOp e = some o) : encOp o = e := by
  unfold decOp at h
  split at h <;> cases h <;> exact ctor_of_asCtor ‹_›

theorem encCmp_of_decCmp {e : Expr} {c : Cmp} (h : decCmp e = some c) : encCmp c = e := by
  unfold decCmp at h
  split at h <;> cases h <;> exact ctor_of_asCtor ‹_›

theorem encTys_of_decTys (e : Expr) : ∀ ts, decTys e = some ts → encTys ts = e := by
  fun_induction decTys e with
  | case1 f t ts t' ts' h1 h2 h3 ih =>
      intro r h
      cases h
      simp only [encTys, listCtor_of_asListCtor h3, encTy_of_decTy h2, ih _ h1]
  | case2 => intro r h; cases h
  | case3 e _ h1 =>
      intro r h
      cases h
      exact listCtor_of_asListCtor h1
  | case4 => intro r h; cases h

theorem encExp_of_decExp (e : Expr) : ∀ x, decExp e = some x → encExp x = e := by
  fun_induction decExp e <;> intro x h <;> cases h
  case case1 =>
    rename_i he ht hb ha hc hf iha ihb iht ihe
    simp only [encExp, ctor_of_asCtor hf, encCmp_of_decCmp hc, iha _ ha, ihb _ hb, iht _ ht,
      ihe _ he]
  case case3 =>
    rename_i hb ha ho hf iha ihb
    simp only [encExp, ctor_of_asCtor hf, encOp_of_decOp ho, iha _ ha, ihb _ hb]
  case case5 =>
    rename_i hi hp hf ih
    simp only [encExp, ctor_of_asCtor hf, encNat_of_decNat hp, ih _ hi]
  case case7 | case8 | case9 =>
    rename_i hn hf
    simp only [encExp, ctor_of_asCtor hf, encNat_of_decNat hn]
  case case11 | case12 =>
    rename_i hf
    exact ctor_of_asCtor hf

theorem encode_decode {e : Expr} {k : K} (h : decode e = some k) : encode k = e := by
  unfold decode at h
  split at h
  · split at h
    · rename_i h0 h1 h2 h3 h4 h5
      cases h
      simp only [encode, ctor_of_asCtor h0, encTys_of_decTys _ _ h1, encExp_of_decExp _ _ h2,
        encExp_of_decExp _ _ h3, encExp_of_decExp _ _ h4, encExp_of_decExp _ _ h5]
    · cases h
  · cases h

end LeanNative.Replace
