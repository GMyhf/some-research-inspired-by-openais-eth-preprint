import NonlinearProgram
import Mathlib.Data.ZMod.Basic

/-! C1: one shared, topologically ordered Boolean AND/NOT circuit compiles to
a shared scalar addition/multiplication circuit. ArithRef distinguishes a
primitive source-table read from an already-written register; copying an
ArithRef does not copy or re-evaluate its producer. -/

namespace Paper6.C1

universe u v
variable {J : Type u} {R : Type v}

inductive BoolGate (J : Type u) (n : Nat) where
  | input (j : J)
  | constant (b : Bool)
  | neg (i : Fin n)
  | conj (i j : Fin n)

inductive BoolCircuit (J : Type u) : Nat → Type u where
  | nil : BoolCircuit J 0
  | snoc {n : Nat} (C : BoolCircuit J n) (g : BoolGate J n) : BoolCircuit J (n+1)

def BoolGate.eval {n : Nat} (g : BoolGate J n) (input : J → Bool) (old : Fin n → Bool) : Bool :=
  match g with
  | .input j => input j
  | .constant b => b
  | .neg i => !(old i)
  | .conj i j => old i && old j

def BoolCircuit.eval (input : J → Bool) : {n : Nat} → BoolCircuit J n → Fin n → Bool
  | _, .nil => Fin.elim0
  | _, .snoc C g => Fin.lastCases (g.eval input (C.eval input)) (C.eval input)

@[simp] theorem BoolCircuit.eval_last {n : Nat} (C : BoolCircuit J n) (g : BoolGate J n)
    (input : J → Bool) : (C.snoc g).eval input (Fin.last n) = g.eval input (C.eval input) := by
  simp [BoolCircuit.eval]

@[simp] theorem BoolCircuit.eval_old {n : Nat} (C : BoolCircuit J n) (g : BoolGate J n)
    (input : J → Bool) (i : Fin n) : (C.snoc g).eval input i.castSucc = C.eval input i := by
  simp [BoolCircuit.eval]

inductive ArithRef (J : Type u) (n : Nat) where
  | raw (j : J) (positive : Bool)
  | constant (b : Bool)
  | register (i : Fin n)

def ArithRef.widen {n : Nat} : ArithRef J n → ArithRef J (n+1)
  | .raw j b => .raw j b
  | .constant b => .constant b
  | .register i => .register i.castSucc

def ArithRef.last (J : Type u) (n : Nat) : ArithRef J (n+1) := .register (Fin.last n)

inductive ArithGate (J : Type u) (n : Nat) where
  | add (a b : ArithRef J n)
  | mul (a b : ArithRef J n)

inductive ArithCircuit (J : Type u) : Nat → Type u where
  | nil : ArithCircuit J 0
  | snoc {n : Nat} (C : ArithCircuit J n) (g : ArithGate J n) : ArithCircuit J (n+1)

def bitValue [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

def bitPair [Zero R] [One R] (b : Bool) : R × R := (bitValue b, bitValue (!b))

@[simp] theorem bitPair_not [Zero R] [One R] (b : Bool) :
    bitPair (R:=R) (!b) = (bitPair (R:=R) b).swap := by cases b <;> rfl

def ArithRef.eval [Zero R] [One R] {n : Nat} (r : ArithRef J n)
    (raw : J → Bool → R) (old : Fin n → R) : R :=
  match r with
  | .raw j b => raw j b
  | .constant b => bitValue b
  | .register i => old i

def ArithGate.eval [Semiring R] {n : Nat} (g : ArithGate J n)
    (raw : J → Bool → R) (old : Fin n → R) : R :=
  match g with
  | .add a b => a.eval raw old + b.eval raw old
  | .mul a b => a.eval raw old * b.eval raw old

def ArithCircuit.eval [Semiring R] (raw : J → Bool → R) :
    {n : Nat} → ArithCircuit J n → Fin n → R
  | _, .nil => Fin.elim0
  | _, .snoc C g => Fin.lastCases (g.eval raw (C.eval raw)) (C.eval raw)

@[simp] theorem ArithRef.eval_widen [Semiring R] {n : Nat} (r : ArithRef J n)
    (a : ArithCircuit J n) (g : ArithGate J n) (raw : J → Bool → R) :
    r.widen.eval raw ((a.snoc g).eval raw) = r.eval raw (a.eval raw) := by
  cases r <;> simp [ArithRef.widen, ArithRef.eval, ArithCircuit.eval]

@[simp] theorem ArithRef.eval_last [Semiring R] {n : Nat}
    (a : ArithCircuit J n) (g : ArithGate J n) (raw : J → Bool → R) :
    (ArithRef.last J n).eval raw ((a.snoc g).eval raw) = g.eval raw (a.eval raw) := by
  simp [ArithRef.last, ArithRef.eval, ArithCircuit.eval]

structure Compiled (J : Type u) (n : Nat) where
  slots : Nat
  code : ArithCircuit J slots
  ports : Fin n → ArithRef J slots × ArithRef J slots

/-- A retained logical gate is subscribed to its two physical output wire
addresses; references to previous gates never expand into terms. -/
def Compiled.read [Semiring R] {n : Nat} (a : Compiled J n)
    (raw : J → Bool → R) (i : Fin n) : R × R :=
  ((a.ports i).1.eval raw (a.code.eval raw), (a.ports i).2.eval raw (a.code.eval raw))

def Compiled.reuse {n : Nat} (a : Compiled J n)
    (out : ArithRef J a.slots × ArithRef J a.slots) : Compiled J (n+1) :=
  ⟨a.slots, a.code, Fin.lastCases out a.ports⟩

/-- AND really appends three scalar gates: `ab`, `a*b̄`, then `ā+a*b̄`.
Both products use the same stored predecessor rail and no producer is copied. -/
def Compiled.appendAnd {n : Nat} (a : Compiled J n) (i j : Fin n) : Compiled J (n+1) :=
  let x := (a.ports i).1
  let nx := (a.ports i).2
  let y := (a.ports j).1
  let ny := (a.ports j).2
  let first := a.code.snoc (.mul x y)
  let second := first.snoc (.mul x.widen ny.widen)
  let done := second.snoc (.add nx.widen.widen (ArithRef.last J (a.slots+1)))
  ⟨a.slots+3, done,
    Fin.lastCases ((ArithRef.last J a.slots).widen.widen, ArithRef.last J (a.slots+2))
      (fun k => ((a.ports k).1.widen.widen.widen, (a.ports k).2.widen.widen.widen))⟩

def Compiled.step {n : Nat} (a : Compiled J n) (g : BoolGate J n) : Compiled J (n+1) :=
  match g with
  | .input j => a.reuse (.raw j true, .raw j false)
  | .constant b => a.reuse (.constant b, .constant (!b))
  | .neg i => a.reuse (a.ports i).swap
  | .conj i j => a.appendAnd i j

def compile : {n : Nat} → BoolCircuit J n → Compiled J n
  | _, .nil => ⟨0, .nil, Fin.elim0⟩
  | _, .snoc C g => (compile C).step g

@[simp] theorem compile_nil_slots : (compile (.nil : BoolCircuit J 0)).slots = 0 := rfl
@[simp] theorem compile_snoc {n : Nat} (C : BoolCircuit J n) (g : BoolGate J n) :
    compile (C.snoc g) = (compile C).step g := rfl

@[simp] theorem Compiled.read_reuse_old [Semiring R] {n : Nat} (a : Compiled J n)
    (out : ArithRef J a.slots × ArithRef J a.slots) (raw : J → Bool → R) (i : Fin n) :
    (a.reuse out).read raw i.castSucc = a.read raw i := by
  simp [Compiled.read, Compiled.reuse]

@[simp] theorem Compiled.read_reuse_last [Semiring R] {n : Nat} (a : Compiled J n)
    (out : ArithRef J a.slots × ArithRef J a.slots) (raw : J → Bool → R) :
    (a.reuse out).read raw (Fin.last n) =
      (out.1.eval raw (a.code.eval raw), out.2.eval raw (a.code.eval raw)) := by
  simp [Compiled.read, Compiled.reuse]

@[simp] theorem Compiled.read_appendAnd_old [Semiring R] {n : Nat} (a : Compiled J n)
    (i j k : Fin n) (raw : J → Bool → R) :
    (a.appendAnd i j).read raw k.castSucc = a.read raw k := by
  simp [Compiled.read, Compiled.appendAnd]

@[simp] theorem Compiled.read_appendAnd_last [Semiring R] {n : Nat} (a : Compiled J n)
    (i j : Fin n) (raw : J → Bool → R) :
    (a.appendAnd i j).read raw (Fin.last n) =
      ((a.read raw i).1 * (a.read raw j).1,
        (a.read raw i).2 + (a.read raw i).1 * (a.read raw j).2) := by
  simp [Compiled.read, Compiled.appendAnd, ArithGate.eval]

theorem and_bitPair [Semiring R] (u v : Bool) :
    ((bitPair (R:=R) u).1 * (bitPair (R:=R) v).1,
      (bitPair (R:=R) u).2 + (bitPair (R:=R) u).1 * (bitPair (R:=R) v).2) =
      bitPair (R:=R) (u && v) := by
  cases u <;> cases v <;> simp [bitPair, bitValue]

/-- C1 gatewise correctness: one compilation for every assignment, proving
both rails at every retained Boolean index. `raw` can be the original pair
of legally addressed table entries, not two arbitrary advice scalars. -/
theorem compile_correct [Semiring R] {n : Nat} (C : BoolCircuit J n)
    (bits : J → Bool) (raw : J → Bool → R)
    (hraw : ∀ j, (raw j true, raw j false) = bitPair (R:=R) (bits j)) :
    ∀ i, (compile C).read raw i = bitPair (C.eval bits i) := by
  induction C with
  | nil =>
      intro i
      exact (Nat.not_lt_zero i.val i.isLt).elim
  | @snoc n prev g ih =>
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [compile_snoc, BoolCircuit.eval_last]
        cases g with
        | input j => simpa [Compiled.step, ArithRef.eval, BoolGate.eval] using hraw j
        | constant b => simp [Compiled.step, ArithRef.eval, BoolGate.eval, bitPair]
        | neg k =>
            simp only [Compiled.step, Compiled.read_reuse_last, Prod.fst_swap, Prod.snd_swap, BoolGate.eval]
            rw [bitPair_not, ← ih k]
            rfl
        | conj a b =>
            simp only [Compiled.step, Compiled.read_appendAnd_last, BoolGate.eval, ih a, ih b]
            exact and_bitPair _ _
      · simp only [compile_snoc, BoolCircuit.eval_old]
        cases g <;> simpa [Compiled.step] using ih k

/-- The selected output of the same compiler for every signed input. -/
theorem compile_correct_family [Semiring R] {X : Type*} {n : Nat} (C : BoolCircuit J n)
    (bits : X → J → Bool) (raw : X → J → Bool → R)
    (hraw : ∀ x j, (raw x j true, raw x j false) = bitPair (R:=R) (bits x j)) :
    ∀ x i, (compile C).read (raw x) i = bitPair (C.eval (bits x) i) :=
  fun x => compile_correct C (bits x) (raw x) (hraw x)

/-- Both truth values really are different residues at any positive fixed
word precision. Along with `compile_correct`, this excludes wrap ambiguity. -/
theorem precision_distinguishes (p : Nat) (hp : 0<p) :
    bitValue (R:=ZMod (2^p)) false ≠ bitValue (R:=ZMod (2^p)) true := by
  change (0:ZMod (2^p)) ≠ 1
  intro h
  have hm : 1 < (2:Nat)^p := by
    cases p with
    | zero => omega
    | succ q =>
        rw [pow_succ]
        have := Nat.two_pow_pos q
        omega
  have hval : (1:ZMod (2^p)).val = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using (ZMod.val_natCast (n:=2^p) 1)
  have hv := congrArg ZMod.val h
  exact Nat.zero_ne_one (by simpa only [ZMod.val_zero, hval] using hv)

#print axioms ArithRef.eval_widen
#print axioms Compiled.read_appendAnd_last
#print axioms and_bitPair
#print axioms compile_correct
#print axioms compile_correct_family
#print axioms precision_distinguishes

end Paper6.C1
