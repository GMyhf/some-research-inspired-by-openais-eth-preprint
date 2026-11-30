import Paper7.QuadraticVerifierGateRows

/-! Arbitrary cuts of an actual shared Boolean DAG. Exactly the selected
gates receive independent bits; the other registers are still evaluated. -/

namespace Paper7.QuadraticVerifier.Selected
open SharedCircuit TruthCNF
open scoped BigOperators
variable {I : Type}

abbrev Sel {n : ℕ} (c : Fin n→Bool) := {i : Fin n // c i=true}

def tail {n : ℕ} (c : Fin (n+1)→Bool) (z : Sel c→Bool) :
    Sel (fun i : Fin n=>c i.succ)→Bool := fun i=>z ⟨i.val.succ,i.property⟩

def evaluate : {n : ℕ}→Program (Gate I) n→(c : Fin n→Bool)→
    (I→Bool)→(Sel c→Bool)→Fin n→Bool
  | _,.empty,_,_,_=>Fin.elim0
  | _,.push p g,c,x,z=>
    let old:=evaluate p (fun i=>c i.succ) x (tail c z)
    Fin.cons (if h:c 0=true then z ⟨0,h⟩ else g.value x old) old

def expected : {n : ℕ}→Program (Gate I) n→(I→Bool)→(Fin n→Bool)→Fin n→Bool
  | _,.empty,_,_=>Fin.elim0
  | _,.push p g,x,w=>Fin.cons (g.value x (fun i=>w i.succ))
      (expected p x (fun i=>w i.succ))

theorem selected_value {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) (j : Fin n) (h : c j=true) :
    evaluate p c x z j=z ⟨j,h⟩ := by
  induction p with
  | empty=>exact Fin.elim0 j
  | @push n p g ih=>
    refine Fin.cases ?_ (fun j h=>?_) j h
    · intro h;simp only [evaluate,Fin.cons_zero,dif_pos h]
    · exact ih (fun i=>c i.succ) (tail c z) j h

theorem unselected_value {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) (j : Fin n) (h : c j≠true) :
    evaluate p c x z j=expected p x (evaluate p c x z) j := by
  induction p with
  | empty=>exact Fin.elim0 j
  | @push n p g ih=>
    refine Fin.cases ?_ (fun j h=>?_) j h
    · intro h;simp only [evaluate,expected,Fin.cons_zero,Fin.cons_succ,dif_neg h]
    · exact ih (fun i=>c i.succ) (tail c z) j h

theorem expected_unique {n : ℕ} (p : Program (Gate I) n) (x : I→Bool)
    (w : Fin n→Bool) : (∀ j,w j=expected p x w j) ↔ w=p.run (Gate.value x) := by
  induction p with
  | empty=>simp [funext_iff]
  | @push n p g ih=>
    rw [Fin.forall_fin_succ]
    simp only [expected,Fin.cons_zero,Fin.cons_succ,ih]
    constructor
    · rintro ⟨now,old⟩
      funext j;refine Fin.cases ?_ (fun j=>congrFun old j) j
      change w 0=g.value x (p.run (Gate.value x))
      exact now.trans (congrArg (g.value x) old)
    · intro h;subst w;exact ⟨rfl,rfl⟩

theorem evaluate_eq {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) (w : Fin n→Bool)
    (selected : ∀ j (h:c j=true),z ⟨j,h⟩=w j)
    (ordinary : ∀ j,c j≠true→w j=expected p x w j) : evaluate p c x z=w := by
  induction p with
  | empty=>exact funext (fun j=>Fin.elim0 j)
  | @push n p g ih=>
    have ho := ih (fun i=>c i.succ) (tail c z) (fun i=>w i.succ)
      (fun j h=>selected j.succ h) (fun j h=>ordinary j.succ h)
    funext j
    refine Fin.cases ?_ (fun j=>congrFun ho j) j
    change (if h:c 0=true then z ⟨0,h⟩ else
      g.value x (evaluate p (fun i=>c i.succ) x (tail c z)))=w 0
    rw [ho]
    split
    · next h=>exact selected 0 h
    · next h=>exact (ordinary 0 h).symm

def Consistent {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) : Prop :=
  ∀ j : Sel c,z j=expected p x (evaluate p c x z) j.val

theorem consistent_iff {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) :
    Consistent p c x z ↔ z=fun j=>p.run (Gate.value x) j.val := by
  constructor
  · intro h
    have hw : evaluate p c x z=p.run (Gate.value x) := by
      apply (expected_unique p x _).mp
      intro j
      by_cases hj:c j=true
      · exact (selected_value p c x z j hj).trans (h ⟨j,hj⟩)
      · exact unselected_value p c x z j hj
    funext j
    exact (selected_value p c x z j.val j.property).symm.trans (congrFun hw j.val)
  · intro hz;subst z
    have hr:= (expected_unique p x (p.run (Gate.value x))).mpr rfl
    have hw := evaluate_eq p c x (fun j=>p.run (Gate.value x) j.val)
      (p.run (Gate.value x)) (fun _ _=>rfl) (fun j _=>hr j)
    intro j;rw [hw];exact hr j.val

theorem consistent_run {n : ℕ} (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) (h : Consistent p c x z) :
    evaluate p c x z=p.run (Gate.value x) := by
  apply (expected_unique p x _).mp
  intro j
  by_cases hj:c j=true
  · exact (selected_value p c x z j hj).trans (h ⟨j,hj⟩)
  · exact unselected_value p c x z j hj

def equation {n : ℕ} (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) : Sel c ⊕ Unit→F
  | .inl j=>GateRows.bit (z j)+GateRows.bit (expected p x (evaluate p c x z) j.val)
  | .inr _=>1+GateRows.bit (evaluate p c x z o)

theorem equation_zero {n : ℕ} (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) :
    (∀ j,equation p o c x z j=0) ↔ Consistent p c x z ∧ evaluate p c x z o=true := by
  have pair (a b : Bool) : GateRows.bit a+GateRows.bit b=0 ↔ a=b := by
    cases a <;> cases b <;> decide
  have pin (a : Bool) : 1+GateRows.bit a=0 ↔ a=true := by cases a <;> decide
  simp only [Sum.forall,equation,pair,pin,forall_const,Consistent]

def solutions {n : ℕ} (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool) :=
  {v : (I→Bool) × (Sel c→Bool) // ∀ j,equation p o c v.1 v.2 j=0}

/-- Bijection with the original accepted inputs; every actual selected
gate is constrained exactly once, and no other gate is a free bit. -/
def solutionEquiv {n : ℕ} (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool) :
    solutions p o c ≃ {x : I→Bool // p.run (Gate.value x) o=true} where
  toFun v:=⟨v.val.1,by
    have h:=(equation_zero p o c _ _).mp v.property
    rw [consistent_run p c _ _ h.1] at h
    exact h.2⟩
  invFun x:=⟨(x.val,fun j=>p.run (Gate.value x.val) j.val),by
    apply (equation_zero p o c _ _).mpr
    have hc:Consistent p c x.val (fun j=>p.run (Gate.value x.val) j.val):=
      (consistent_iff p c x.val _).mpr rfl
    exact ⟨hc,by rw [consistent_run p c _ _ hc];exact x.property⟩⟩
  left_inv v:=by
    apply Subtype.ext
    change (v.val.1,fun j : Sel c=>p.run (Gate.value v.val.1) j.val)=v.val
    apply Prod.ext
    · rfl
    exact ((consistent_iff p c _ _).mp ((equation_zero p o c _ _).mp v.property).1).symm
  right_inv _:=rfl

theorem exact_count [Fintype I] {n : ℕ} (p : Program (Gate I) n) (o : Fin n)
    (c : Fin n→Bool) : Nat.card (solutions p o c)=
      Nat.card {x : I→Bool // p.run (Gate.value x) o=true} :=
  Nat.card_congr (solutionEquiv p o c)

theorem sizes {n : ℕ} (c : Fin n→Bool) [Fintype I] :
    Fintype.card (I ⊕ Sel c)=Fintype.card I+Fintype.card (Sel c) ∧
    Fintype.card (Sel c ⊕ Unit)=Fintype.card (Sel c)+1 ∧ Fintype.card (Sel c)≤n := by
  refine ⟨Fintype.card_sum,?_ ,?_⟩
  · simp
  · simpa using Fintype.card_subtype_le (fun i : Fin n=>c i=true)

#print axioms consistent_iff
#print axioms equation_zero
#print axioms solutionEquiv
#print axioms exact_count
end Paper7.QuadraticVerifier.Selected
