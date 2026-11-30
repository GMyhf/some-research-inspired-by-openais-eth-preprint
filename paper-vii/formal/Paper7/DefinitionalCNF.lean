import Paper7.SharedCircuit
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A parsimonious, width-three CNF compiler for actual shared Boolean DAGs

Every auxiliary register is constrained to its unique gate value. The source
input variables remain independent. This is a concrete list-of-clauses encoding,
not a hypothesis that a unique-extension encoding happens to exist.
-/

namespace Paper7.DefinitionalCNF

open SharedCircuit

abbrev Literal (V : Type*) := V × Bool
abbrev Clause (V : Type*) := List (Literal V)
abbrev CNF (V : Type*) := List (Clause V)

def literalValue {V : Type*} (assignment : V → Bool) (literal : Literal V) : Bool :=
  if literal.2 then assignment literal.1 else !(assignment literal.1)

def clauseValue {V : Type*} (assignment : V → Bool) (clause : Clause V) : Bool :=
  clause.any (literalValue assignment)

def Holds {V : Type*} (formula : CNF V) (assignment : V → Bool) : Prop :=
  ∀ clause ∈ formula, clauseValue assignment clause = true

def rename {V W : Type*} (f : V → W) (formula : CNF V) : CNF W :=
  formula.map (fun clause => clause.map (fun literal => (f literal.1,literal.2)))

theorem holds_rename {V W : Type*} (f : V → W) (formula : CNF V) (x : W → Bool) :
    Holds (rename f formula) x ↔ Holds formula (x ∘ f) := by
  have he (c : Clause V) :
      clauseValue x (c.map (fun literal => (f literal.1,literal.2))) =
        clauseValue (x ∘ f) c := by
    simp only [clauseValue, List.any_map]
    rfl
  constructor
  · intro h c hc
    exact (he c) ▸ h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    rw [he]
    exact h d hd

theorem holds_append {V : Type*} (a b : CNF V) (x : V → Bool) :
    Holds (a++b) x ↔ Holds a x ∧ Holds b x := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨ha,hb⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ha c hc
    · exact hb c hc

variable {I : Type*}

def liftVar {n : ℕ} : I ⊕ Fin n → I ⊕ Fin (n+1) := Sum.map id Fin.succ

def gateClauses {n : ℕ} (g : BoolGate I n) : CNF (I ⊕ Fin (n+1)) :=
  match g with
  | .input i =>
      [[(.inr 0,false),(.inl i,true)],[(.inr 0,true),(.inl i,false)]]
  | .constant b => [[(.inr 0,b)]]
  | .nand i j =>
      [[(.inr i.succ,true),(.inr 0,true)],
       [(.inr j.succ,true),(.inr 0,true)],
       [(.inr i.succ,false),(.inr j.succ,false),(.inr 0,false)]]

theorem gate_equation {n : ℕ} (g : BoolGate I n) (x : I → Bool)
    (w : Fin (n+1) → Bool) :
    Holds (gateClauses g) (Sum.elim x w) ↔
      w 0 = BoolGate.interpret x g (fun i => w i.succ) := by
  cases g with
  | input i =>
    cases h : w 0 <;> cases hi : x i <;>
      simp [gateClauses, Holds, clauseValue, literalValue, BoolGate.interpret, h, hi]
  | constant b =>
    cases h : w 0 <;> cases b <;>
      simp [gateClauses, Holds, clauseValue, literalValue, BoolGate.interpret, h]
  | nand i j =>
    cases h : w 0 <;> cases hi : w i.succ <;> cases hj : w j.succ <;>
      simp [gateClauses, Holds, clauseValue, literalValue, BoolGate.interpret, h, hi, hj]

def encode : {n : ℕ} → Program (BoolGate I) n → CNF (I ⊕ Fin n)
  | _, .empty => []
  | _, .push previous gate => rename liftVar (encode previous) ++ gateClauses gate

/-- Every satisfying extension is the actual register-by-register evaluation,
and that evaluation always satisfies the clauses. -/
theorem unique_extension {n : ℕ} (p : Program (BoolGate I) n)
    (x : I → Bool) (w : Fin n → Bool) :
    Holds (encode p) (Sum.elim x w) ↔ w = p.run (BoolGate.interpret x) := by
  induction p with
  | empty => simp [encode, Holds, funext_iff]
  | @push n previous gate ih =>
    rw [encode, holds_append, holds_rename, gate_equation]
    have henv : Sum.elim x w ∘ liftVar = Sum.elim x (fun i => w i.succ) := by
      funext a
      cases a <;> rfl
    rw [henv, ih]
    constructor
    · rintro ⟨hold, hnew⟩
      funext i
      refine Fin.cases ?_ (fun j => congrFun hold j) i
      change w 0 = BoolGate.interpret x gate (previous.run (BoolGate.interpret x))
      rw [← hold]
      exact hnew
    · intro hw
      subst w
      exact ⟨rfl,rfl⟩

theorem gate_clause_count {n : ℕ} (g : BoolGate I n) : (gateClauses g).length ≤ 3 := by
  cases g <;> simp [gateClauses]

theorem gate_clause_width {n : ℕ} (g : BoolGate I n) :
    ∀ c ∈ gateClauses g, c.length ≤ 3 := by
  cases g <;> simp [gateClauses]

theorem clause_count {n : ℕ} (p : Program (BoolGate I) n) : (encode p).length ≤ 3*n := by
  induction p with
  | empty => simp [encode]
  | push previous gate ih =>
    have hg := gate_clause_count gate
    simp only [encode, List.length_append, rename, List.length_map]
    omega

theorem clause_width {n : ℕ} (p : Program (BoolGate I) n) :
    ∀ c ∈ encode p, c.length ≤ 3 := by
  induction p with
  | empty => simp [encode]
  | push previous gate ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
      simpa using ih old hold
    · exact gate_clause_width gate c hc

def withOutput {n : ℕ} (p : Program (BoolGate I) n) (out : Fin n) : CNF (I ⊕ Fin n) :=
  encode p ++ [[(.inr out,true)]]

theorem output_characterization {n : ℕ} (p : Program (BoolGate I) n) (out : Fin n)
    (x : I → Bool) (w : Fin n → Bool) :
    Holds (withOutput p out) (Sum.elim x w) ↔
      w = p.run (BoolGate.interpret x) ∧ p.run (BoolGate.interpret x) out = true := by
  rw [withOutput, holds_append, unique_extension]
  simp only [Holds, List.mem_singleton, forall_eq, clauseValue, List.any_cons,
    literalValue, reduceIte, Sum.elim_inr, List.any_nil, Bool.or_false]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩

/-- The complete CNF has at most three clauses per source instruction plus
one output pin, and each clause has at most three literals. -/
theorem output_size {n : ℕ} (p : Program (BoolGate I) n) (out : Fin n) :
    (withOutput p out).length ≤ 3*n+1 ∧
      ∀ c ∈ withOutput p out, c.length ≤ 3 := by
  constructor
  · simpa [withOutput] using Nat.add_le_add_right (clause_count p) 1
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact clause_width p c hc
    · simp only [List.mem_singleton] at hc
      subst c
      simp

/-- The bijection is explicit, so the compiler is parsimonious, including
when input variables are unused or gates are reused. -/
def solutionEquiv {n : ℕ} (p : Program (BoolGate I) n) (out : Fin n) :
    {v : I ⊕ Fin n → Bool // Holds (withOutput p out) v} ≃
      {x : I → Bool // p.run (BoolGate.interpret x) out = true} where
  toFun v := ⟨fun i => v.val (.inl i), by
    have he : Sum.elim (fun i => v.val (.inl i)) (fun j => v.val (.inr j)) = v.val := by
      funext a
      cases a <;> rfl
    exact ((output_characterization p out _ _).mp (he ▸ v.property)).2⟩
  invFun x := ⟨Sum.elim x.val (p.run (BoolGate.interpret x.val)),
    (output_characterization p out _ _).mpr ⟨rfl,x.property⟩⟩
  left_inv v := by
    apply Subtype.ext
    have he : Sum.elim (fun i => v.val (.inl i)) (fun j => v.val (.inr j)) = v.val := by
      funext a
      cases a <;> rfl
    have hw := ((output_characterization p out _ _).mp (he ▸ v.property)).1
    funext a
    cases a with
    | inl i => rfl
    | inr j => exact (congrFun hw j).symm
  right_inv x := by rfl

theorem parsimonious_count [Fintype I] {n : ℕ}
    (p : Program (BoolGate I) n) (out : Fin n) :
    Nat.card {v : I ⊕ Fin n → Bool // Holds (withOutput p out) v} =
      Nat.card {x : I → Bool // p.run (BoolGate.interpret x) out = true} :=
  Nat.card_congr (solutionEquiv p out)

#print axioms gate_equation
#print axioms unique_extension
#print axioms clause_count
#print axioms clause_width
#print axioms output_characterization
#print axioms output_size
#print axioms solutionEquiv
#print axioms parsimonious_count

end Paper7.DefinitionalCNF
