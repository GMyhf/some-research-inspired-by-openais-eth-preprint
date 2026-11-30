import Paper7.DefinitionalCNF
import Paper7.BooleanExpressions

/-! Concrete truth-table CNF encoding of shared fan-in-two Boolean DAGs.
An arbitrary binary Boolean operation needs four width-three clauses.
Every gate value, including an inactive test's internal values, is unique. -/

namespace Paper7.TruthCNF

open SharedCircuit DefinitionalCNF

inductive Gate (I : Type) (n : ℕ) where
  | input (i : I)
  | constant (b : Bool)
  | binary (op : Bool → Bool → Bool) (i j : Fin n)

variable {I : Type}

def Gate.value (x : I → Bool) {n : ℕ} (g : Gate I n) (old : Fin n → Bool) : Bool :=
  match g with
  | .input i => x i
  | .constant b => b
  | .binary op i j => op (old i) (old j)

def gateClauses {n : ℕ} (g : Gate I n) : CNF (I ⊕ Fin (n+1)) :=
  match g with
  | .input i => [[(.inr 0,false),(.inl i,true)],[(.inr 0,true),(.inl i,false)]]
  | .constant b => [[(.inr 0,b)]]
  | .binary op i j =>
    [(false,false),(false,true),(true,false),(true,true)].map (fun p =>
      [(.inr i.succ,!p.1),(.inr j.succ,!p.2),(.inr 0,op p.1 p.2)])

theorem gate_equation {n : ℕ} (g : Gate I n) (x : I → Bool) (w : Fin (n+1) → Bool) :
    Holds (gateClauses g) (Sum.elim x w) ↔ w 0=g.value x (fun i => w i.succ) := by
  cases g with
  | input i =>
    cases h : w 0 <;> cases hi : x i <;>
      simp [gateClauses,Holds,clauseValue,literalValue,Gate.value,h,hi]
  | constant b =>
    cases h : w 0 <;> cases b <;>
      simp [gateClauses,Holds,clauseValue,literalValue,Gate.value,h]
  | binary op i j =>
    cases h : w 0 <;> cases hi : w i.succ <;> cases hj : w j.succ <;>
      simp only [gateClauses,List.map_cons,List.map_nil,Holds,List.mem_cons,
        List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,clauseValue,List.any_cons,
        List.any_nil,literalValue,Sum.elim_inr,Bool.not_false,Bool.not_true,
        if_true,Bool.false_eq_true,if_false,Gate.value,h,hi,hj] <;>
      simp

def encode : {n : ℕ} → Program (Gate I) n → CNF (I ⊕ Fin n)
  | _, .empty => []
  | _, .push p g => rename liftVar (encode p)++gateClauses g

theorem unique_extension {n : ℕ} (p : Program (Gate I) n) (x : I → Bool) (w : Fin n → Bool) :
    Holds (encode p) (Sum.elim x w) ↔ w=p.run (Gate.value x) := by
  induction p with
  | empty => simp [encode,Holds,funext_iff]
  | @push n p g ih =>
    rw [encode,holds_append,holds_rename,gate_equation]
    have he : Sum.elim x w ∘ liftVar=Sum.elim x (fun i => w i.succ) := by
      funext a
      cases a <;> rfl
    rw [he,ih]
    constructor
    · rintro ⟨ho,hn⟩
      funext i
      refine Fin.cases ?_ (fun j => congrFun ho j) i
      change w 0=g.value x (p.run (Gate.value x))
      rw [← ho]
      exact hn
    · intro hw
      subst w
      exact ⟨rfl,rfl⟩

theorem gate_count {n : ℕ} (g : Gate I n) : (gateClauses g).length≤4 := by
  cases g <;> simp [gateClauses]

theorem gate_width {n : ℕ} (g : Gate I n) : ∀ c∈gateClauses g, c.length≤3 := by
  cases g <;> simp [gateClauses]

theorem clause_count {n : ℕ} (p : Program (Gate I) n) : (encode p).length≤4*n := by
  induction p with
  | empty => simp [encode]
  | push p g ih =>
    have hg := gate_count g
    simp only [encode,List.length_append,rename,List.length_map]
    omega

theorem clause_width {n : ℕ} (p : Program (Gate I) n) : ∀ c∈encode p, c.length≤3 := by
  induction p with
  | empty => simp [encode]
  | push p g ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      simpa using ih k hk
    · exact gate_width g c hc

def withOutput {n : ℕ} (p : Program (Gate I) n) (o : Fin n) : CNF (I ⊕ Fin n) :=
  encode p++[[(.inr o,true)]]

theorem output_characterization {n : ℕ} (p : Program (Gate I) n) (o : Fin n)
    (x : I → Bool) (w : Fin n → Bool) :
    Holds (withOutput p o) (Sum.elim x w) ↔
      w=p.run (Gate.value x) ∧ p.run (Gate.value x) o=true := by
  rw [withOutput,holds_append,unique_extension]
  simp only [Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,
    literalValue,reduceIte,Sum.elim_inr,List.any_nil,Bool.or_false]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩

theorem output_size {n : ℕ} (p : Program (Gate I) n) (o : Fin n) :
    (withOutput p o).length≤4*n+1 ∧ ∀ c∈withOutput p o, c.length≤3 := by
  constructor
  · simpa [withOutput] using Nat.add_le_add_right (clause_count p) 1
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact clause_width p c hc
    · simp only [List.mem_singleton] at hc
      subst c
      simp

def solutionEquiv {n : ℕ} (p : Program (Gate I) n) (o : Fin n) :
    {v : I ⊕ Fin n → Bool // Holds (withOutput p o) v} ≃
      {x : I → Bool // p.run (Gate.value x) o=true} where
  toFun v := ⟨fun i => v.val (.inl i),by
    have he : Sum.elim (fun i => v.val (.inl i)) (fun j => v.val (.inr j))=v.val := by
      funext a
      cases a <;> rfl
    exact ((output_characterization p o _ _).mp (he ▸ v.property)).2⟩
  invFun x := ⟨Sum.elim x.val (p.run (Gate.value x.val)),
    (output_characterization p o _ _).mpr ⟨rfl,x.property⟩⟩
  left_inv v := by
    apply Subtype.ext
    have he : Sum.elim (fun i => v.val (.inl i)) (fun j => v.val (.inr j))=v.val := by
      funext a
      cases a <;> rfl
    have hw := ((output_characterization p o _ _).mp (he ▸ v.property)).1
    funext a
    cases a with
    | inl i => rfl
    | inr j => exact (congrFun hw j).symm
  right_inv x := rfl

def ofNandGate {n : ℕ} : BoolGate I n → Gate I n
  | .input i => .input i
  | .constant b => .constant b
  | .nand i j => .binary (fun a b => !(a && b)) i j

def ofNand : {n : ℕ} → Program (BoolGate I) n → Program (Gate I) n
  | _, .empty => .empty
  | _, .push p g => .push (ofNand p) (ofNandGate g)

theorem ofNand_correct {n : ℕ} (p : Program (BoolGate I) n) (x : I → Bool) :
    (ofNand p).run (Gate.value x)=p.run (BoolGate.interpret x) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    simp only [ofNand,Program.run,ih]
    cases g <;> rfl

#print axioms gate_equation
#print axioms unique_extension
#print axioms output_size
#print axioms solutionEquiv
#print axioms ofNand_correct

end Paper7.TruthCNF
