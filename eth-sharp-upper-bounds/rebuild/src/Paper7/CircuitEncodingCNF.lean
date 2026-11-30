import Paper7.CircuitEncodingSource

/-! Parsimonious width-three clauses using precisely the declared
primary inputs plus one auxiliary variable for each non-input record. -/

namespace Paper7.CircuitEncoding
open SharedCircuit DefinitionalCNF
variable {I : Type} {n : ℕ}

def clauses : Op I n → CNF (Wire I (n+1))
  | .constant b => [[(.inr 0,b)]]
  | .unary f a => [false,true].map fun u => [(lift a,!u),(.inr 0,f u)]
  | .binary f a b => [(false,false),(false,true),(true,false),(true,true)].map fun z =>
      [(lift a,!z.1),(lift b,!z.2),(.inr 0,f z.1 z.2)]

theorem gate_equation (g : Op I n) (z : Wire I (n+1)→Bool) :
    Holds (clauses g) z ↔ z (.inr 0)=g.apply (z∘lift) := by
  cases g with
  | constant b => cases h : z (.inr 0) <;> cases b <;> simp [clauses,Holds,clauseValue,literalValue,Op.apply,h]
  | unary f a =>
    cases h : z (.inr 0) <;> cases ha : z (lift a) <;>
      simp only [clauses,List.map_cons,List.map_nil,Holds,List.mem_cons,List.not_mem_nil,or_false,
        forall_eq_or_imp,forall_eq,clauseValue,List.any_cons,List.any_nil,literalValue,Op.apply,
        Function.comp_apply,h,ha,Bool.not_false,Bool.not_true,reduceIte,Bool.or_false] <;> simp
  | binary f a b =>
    cases h : z (.inr 0) <;> cases ha : z (lift a) <;> cases hb : z (lift b) <;>
      simp only [clauses,List.map_cons,List.map_nil,Holds,List.mem_cons,List.not_mem_nil,or_false,
        forall_eq_or_imp,forall_eq,clauseValue,List.any_cons,List.any_nil,literalValue,Op.apply,
        Function.comp_apply,h,ha,hb,Bool.not_false,Bool.not_true,reduceIte,Bool.or_false] <;> simp

def base : {n : ℕ} → Program (Op I) n → CNF (Wire I n)
  | _,.empty => []
  | _,.push p g => rename lift (base p)++clauses g

theorem extension (p : Program (Op I) n) (x : I→Bool) (z : Fin n→Bool) :
    Holds (base p) (Sum.elim x z) ↔ z=p.run (Op.value x) := by
  induction p with
  | empty => simp [base,Holds,funext_iff]
  | push p g ih =>
    rw [base,holds_append,holds_rename,gate_equation]
    have previous : Sum.elim x z∘lift=Sum.elim x (z∘Fin.succ) := by funext i; cases i <;> rfl
    rw [previous,ih]
    constructor
    · rintro ⟨old,current⟩
      funext i
      refine Fin.cases ?_ (fun j => congrFun old j) i
      change z 0=g.apply (Sum.elim x (p.run (Op.value x)))
      exact current.trans (by rw [old])
    · rintro rfl
      exact ⟨rfl,rfl⟩

def formula (c : Circuit I) : CNF (Wire I c.gates) := base c.table++[[(c.output,true)]]

theorem satisfies (c : Circuit I) (x : I→Bool) (z : Fin c.gates→Bool) :
    Holds (formula c) (Sum.elim x z) ↔ z=c.table.run (Op.value x) ∧ c.eval x=true := by
  rw [formula,holds_append,extension]
  simp only [Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,literalValue,reduceIte,
    List.any_nil,Bool.or_false]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

def solutionEquiv (c : Circuit I) : {z : Wire I c.gates→Bool // Holds (formula c) z} ≃
    {x : I→Bool // c.eval x=true} where
  toFun z := ⟨z.val∘Sum.inl,by
    have eq : Sum.elim (z.val∘Sum.inl) (z.val∘Sum.inr)=z.val := by funext i; cases i <;> rfl
    exact ((satisfies c _ _).mp (eq ▸ z.property)).2⟩
  invFun x := ⟨Sum.elim x.val (c.table.run (Op.value x.val)),(satisfies c _ _).mpr ⟨rfl,x.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    have eq : Sum.elim (z.val∘Sum.inl) (z.val∘Sum.inr)=z.val := by funext i; cases i <;> rfl
    have pin := ((satisfies c _ _).mp (eq ▸ z.property)).1
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (congrFun pin j).symm
  right_inv _ := rfl

theorem gate_size (g : Op I n) : (clauses g).length≤4 ∧ ∀c∈clauses g,c.length≤3 := by
  cases g <;> simp [clauses]

theorem base_size (p : Program (Op I) n) : (base p).length≤4*n ∧ ∀c∈base p,c.length≤3 := by
  induction p with
  | empty => simp [base]
  | @push k p g ih =>
    have size := gate_size g
    constructor
    · simp only [base,List.length_append,rename,List.length_map]
      omega
    · intro c h
      rcases List.mem_append.mp h with old | added
      · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp old
        simpa only [List.length_map] using ih.2 a mem
      · exact size.2 c added

theorem formula_size (c : Circuit (Fin w)) :
    Fintype.card (Wire (Fin w) c.gates)=w+c.gates ∧
    (formula c).length≤4*c.gates+1 ∧ ∀d∈formula c,d.length≤3 := by
  refine ⟨by simp [Wire],?_,?_⟩
  · simpa [formula] using Nat.add_le_add_right (base_size c.table).1 1
  · intro d h
    rcases List.mem_append.mp h with a | b
    · exact (base_size c.table).2 d a
    · simp only [List.mem_singleton] at b
      subst d
      simp

end Paper7.CircuitEncoding
#print axioms Paper7.CircuitEncoding.solutionEquiv
#print axioms Paper7.CircuitEncoding.formula_size
