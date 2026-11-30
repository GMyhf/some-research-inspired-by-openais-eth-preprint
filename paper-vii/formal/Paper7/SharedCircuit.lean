import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Shared straight-line circuits and a concrete Boolean simulation

The register order is part of the syntax. A use of an old register is a wire
reference, not a copy of the program that computed it. The compiler below
preserves this convention and supplies a genuine bound on target instructions.
-/

namespace Paper7.SharedCircuit

inductive Program (G : ℕ → Type*) : ℕ → Type _ where
  | empty : Program G 0
  | push {n : ℕ} (previous : Program G n) (gate : G n) : Program G (n+1)

def Program.run {G : ℕ → Type*} {A : Type*}
    (interpret : {n : ℕ} → G n → (Fin n → A) → A) :
    {n : ℕ} → Program G n → Fin n → A
  | _, .empty => Fin.elim0
  | _, .push previous gate =>
      Fin.cases (interpret gate (previous.run interpret)) (previous.run interpret)

inductive ArithGate (I R : Type*) (n : ℕ) where
  | input (i : I)
  | constant (r : R)
  | add (i j : Fin n)
  | sub (i j : Fin n)
  | mul (i j : Fin n)
  | oneMinus (i : Fin n)

variable {I R S : Type*}

def ArithGate.interpret [Ring R] (input : I → R) {n : ℕ}
    (g : ArithGate I R n) (old : Fin n → R) : R :=
  match g with
  | .input i => input i
  | .constant r => r
  | .add i j => old i + old j
  | .sub i j => old i - old j
  | .mul i j => old i * old j
  | .oneMinus i => 1-old i

def ArithGate.mapConstants (f : R → S) {n : ℕ} : ArithGate I R n → ArithGate I S n
  | .input i => .input i
  | .constant r => .constant (f r)
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .oneMinus i => .oneMinus i

def Program.mapConstants (f : R → S) :
    {n : ℕ} → Program (ArithGate I R) n → Program (ArithGate I S) n
  | _, .empty => .empty
  | _, .push previous gate => .push (previous.mapConstants f) (gate.mapConstants f)

def Program.values [Ring R] {n : ℕ} (p : Program (ArithGate I R) n) (x : I → R) :
    Fin n → R := p.run (ArithGate.interpret x)

theorem gate_naturality [Ring R] [Ring S] (f : R →+* S)
    (x : I → R) {n : ℕ} (g : ArithGate I R n) (old : Fin n → R) :
    ArithGate.interpret (f ∘ x) (g.mapConstants f) (f ∘ old) =
      f (ArithGate.interpret x g old) := by
  cases g <;> simp [ArithGate.interpret, ArithGate.mapConstants]

/-- Common topology, actual register references, and exactly the same number
of arithmetic instructions commute with every ring homomorphism. -/
theorem program_naturality [Ring R] [Ring S] (f : R →+* S)
    {n : ℕ} (p : Program (ArithGate I R) n) (x : I → R) (i : Fin n) :
    (p.mapConstants f).values (f ∘ x) i = f (p.values x i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | push previous gate ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    change ArithGate.interpret (f ∘ x) (gate.mapConstants f)
      ((previous.mapConstants f).values (f ∘ x)) =
      f (ArithGate.interpret x gate (previous.values x))
    have he : (previous.mapConstants f).values (f ∘ x) = f ∘ previous.values x :=
      funext ih
    rw [he]
    exact gate_naturality f x gate _

noncomputable def Program.formal [CommRing R] {n : ℕ}
    (p : Program (ArithGate I R) n) : Program (ArithGate I (MvPolynomial I R)) n :=
  p.mapConstants MvPolynomial.C

/-- The polynomial output is obtained by evaluating the same shared DAG over
the free coefficient algebra, with no gate duplication. -/
theorem formal_output [CommRing R] {n : ℕ} (p : Program (ArithGate I R) n)
    (x : I → R) (i : Fin n) :
    MvPolynomial.eval x (p.formal.values MvPolynomial.X i) = p.values x i := by
  have hh := program_naturality (MvPolynomial.eval x) p.formal MvPolynomial.X i
  have hc : p.formal.mapConstants (MvPolynomial.eval x) = p := by
    clear hh i
    induction p with
    | empty => rfl
    | push previous gate ih =>
      change Program.push
        (previous.formal.mapConstants (MvPolynomial.eval x))
        ((gate.mapConstants MvPolynomial.C).mapConstants (MvPolynomial.eval x)) = _
      rw [ih]
      congr 1
      cases gate <;> simp [ArithGate.mapConstants]
  rw [hc] at hh
  have hx : (MvPolynomial.eval x) ∘ MvPolynomial.X = x := by
    funext j
    simp
  rw [hx] at hh
  exact hh.symm

inductive BoolGate (I : Type*) (n : ℕ) where
  | input (i : I)
  | constant (b : Bool)
  | nand (i j : Fin n)

def BoolGate.interpret (x : I → Bool) {n : ℕ}
    (g : BoolGate I n) (old : Fin n → Bool) : Bool :=
  match g with
  | .input i => x i
  | .constant b => b
  | .nand i j => !(old i && old j)

def bit [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

@[simp] theorem bit_false [Zero R] [One R] : bit (R := R) false = 0 := rfl
@[simp] theorem bit_true [Zero R] [One R] : bit (R := R) true = 1 := rfl

theorem nand_arithmetic [Ring R] (a b : Bool) :
    1-bit (R := R) a * bit b = bit (!(a && b)) := by
  cases a <;> cases b <;> simp

structure Compiled (I R : Type*) (n : ℕ) where
  length : ℕ
  body : Program (ArithGate I R) length
  port : Fin n → Fin length

def Compiled.pushOne {n : ℕ} (c : Compiled I R n) (g : ArithGate I R c.length) :
    Compiled I R (n+1) where
  length := c.length+1
  body := .push c.body g
  port := Fin.cases 0 (fun i => (c.port i).succ)

def Compiled.pushNand {n : ℕ} (c : Compiled I R n) (i j : Fin n) :
    Compiled I R (n+1) where
  length := c.length+2
  body := .push (.push c.body (.mul (c.port i) (c.port j))) (.oneMinus 0)
  port := Fin.cases 0 (fun k => (c.port k).succ.succ)

def compile [Zero R] [One R] :
    {n : ℕ} → Program (BoolGate I) n → Compiled I R n
  | _, .empty => ⟨0,.empty,Fin.elim0⟩
  | _, .push previous (.input i) => (compile previous).pushOne (.input i)
  | _, .push previous (.constant b) => (compile previous).pushOne (.constant (bit b))
  | _, .push previous (.nand i j) => (compile previous).pushNand i j

theorem compiled_gate_count [Zero R] [One R] {n : ℕ}
    (p : Program (BoolGate I) n) : (compile (R := R) p).length ≤ 2*n := by
  induction p with
  | empty => simp [compile]
  | push previous gate ih =>
    cases gate <;> simp only [compile, Compiled.pushOne, Compiled.pushNand] <;> omega

/-- Every source register, including one with arbitrary fan-out, is recovered
at its designated target register. The ring is arbitrary. -/
theorem compiled_values [Ring R] {n : ℕ} (p : Program (BoolGate I) n)
    (x : I → Bool) (i : Fin n) :
    (compile (R := R) p).body.values (bit ∘ x) ((compile p).port i) =
      bit (p.run (BoolGate.interpret x) i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | push previous gate ih =>
    cases gate with
    | input j =>
      refine Fin.cases ?_ (fun k => ih k) i
      rfl
    | constant b =>
      refine Fin.cases ?_ (fun k => ih k) i
      rfl
    | nand j k =>
      refine Fin.cases ?_ (fun a => ih a) i
      change 1 -
        (compile previous).body.values (bit ∘ x) ((compile previous).port j) *
        (compile previous).body.values (bit ∘ x) ((compile previous).port k) =
        bit (!(previous.run (BoolGate.interpret x) j && previous.run (BoolGate.interpret x) k))
      rw [ih j, ih k]
      exact nand_arithmetic _ _

/-- A concrete size-preserving interpretation of Boolean NAND circuits in
ordinary word arithmetic. No higher-bit inspection, inverse, or normalization
instruction is needed when the input wires themselves are literal bits. -/
theorem boolean_simulation [Ring R] {n : ℕ} (p : Program (BoolGate I) n) :
    ∃ (m : ℕ) (q : Program (ArithGate I R) m) (ports : Fin n → Fin m),
      m ≤ 2*n ∧ ∀ (x : I → Bool) (i : Fin n),
        q.values (bit ∘ x) (ports i) = bit (p.run (BoolGate.interpret x) i) :=
  ⟨_, (compile p).body, (compile p).port, compiled_gate_count p, compiled_values p⟩

#print axioms gate_naturality
#print axioms program_naturality
#print axioms formal_output
#print axioms nand_arithmetic
#print axioms compiled_gate_count
#print axioms compiled_values
#print axioms boolean_simulation

end Paper7.SharedCircuit
