import Paper7.UniversalSemantics

namespace Paper7.UniversalOutput

open SharedCircuit TruthComposition TruthInlining BooleanExpressions UniversalCodec
open UniversalExecution UniversalSemantics HamiltonianReachCircuit

def selector (s : ℕ) : Expr (Fin (width s) ⊕ Fin s) :=
  anyExpr (List.ofFn (fun i : Fin s => .and
    (UniversalRow.test (width s) Sum.inl (FiniteThreshold.digits (width s) i.val))
    (.input (.inr i))))

theorem index_bound {s : ℕ} (i : Fin s) : i.val<2^width s := by
  have h := Nat.le_pow_clog (b:=2) (by decide) (2+s+s^2)
  have hi := i.isLt
  dsimp [width]
  omega

theorem digits_injective {s : ℕ} (i j : Fin s)
    (h : FiniteThreshold.digits (width s) i.val=FiniteThreshold.digits (width s) j.val) : i=j := by
  apply Fin.ext
  have hh := congrArg FiniteThreshold.number h
  simpa only [FiniteThreshold.number_digits _ _ (index_bound i),
    FiniteThreshold.number_digits _ _ (index_bound j)] using hh

theorem selection {s : ℕ} (d : Fin (width s) → Bool) (v : Fin s → Bool) :
    (selector s).eval (Sum.elim d v)=true ↔
      ∃ i : Fin s,FiniteThreshold.digits (width s) i.val=d ∧ v i=true := by
  rw [selector,anyExpr_eval]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    rw [Expr.eval,Bool.and_eq_true,UniversalRow.test_value] at hv
    exact ⟨i,hv⟩
  · rintro ⟨i,hi,hv⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    rw [Expr.eval,Bool.and_eq_true,UniversalRow.test_value]
    exact ⟨hi,hv⟩

theorem select_index {s : ℕ} (i : Fin s) (v : Fin s → Bool) :
    (selector s).eval (Sum.elim (FiniteThreshold.digits (width s) i.val) v)=v i := by
  apply Bool.eq_iff_iff.mpr
  rw [selection]
  constructor
  · rintro ⟨j,hj,hv⟩
    exact digits_injective j i hj ▸ hv
  · intro h
    exact ⟨i,rfl,h⟩

theorem selector_cost (s : ℕ) : (selector s).charge≤s*(4*width s+7)+1 := by
  rw [selector,anyExpr_charge,List.length_ofFn]
  have hh := UniversalRow.map_sum_le (List.ofFn (fun i : Fin s => Expr.and
    (UniversalRow.test (width s) Sum.inl (FiniteThreshold.digits (width s) i.val))
    (.input (.inr i)))) Expr.charge (4*width s+4) (by
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      have ht := UniversalRow.test_cost (width s) (Sum.inl : Fin (width s) → Fin (width s)⊕Fin s)
        (FiniteThreshold.digits (width s) i.val)
      simp only [Expr.charge]
      omega)
  rw [List.length_ofFn] at hh
  calc
    _≤s*(4*width s+4)+3*s+1 := Nat.add_le_add_right (Nat.add_le_add_right hh _) _
    _=_ := by ring

def finishExpr (s : ℕ) (p : State (UniversalExecution.Input s) s) :
    Expr (UniversalExecution.Input s ⊕ Fin p.length) :=
  .and (.input (.inr p.valid)) ((selector s).map (Sum.elim
    (fun j => .inl (.inl (Fin.last s,j))) (fun i => .inr (p.values i))))

def verifier (s : ℕ) : Circuit (UniversalExecution.Input s) :=
  let p := build s s le_rfl
  let q := ofExpr (finishExpr s p)
  let a := expand p.body id q.body
  ⟨a.length,a.body,a.fresh q.output⟩

theorem verifier_value (s : ℕ) (d : ℕ → Fin (width s) → Bool) (x : Fin s → Bool) :
    (verifier s).eval (assignment d x)=
      (validity (build s s le_rfl) (assignment d x) &&
      (selector s).eval (Sum.elim (d s) (values (build s s le_rfl) (assignment d x)))) := by
  let p := build s s le_rfl
  let q := ofExpr (finishExpr s p)
  have hh := (expand_correct p.body id q.body (assignment d x)).2 q.output
  change (expand p.body id q.body).body.run (TruthCNF.Gate.value (assignment d x))
    ((expand p.body id q.body).fresh q.output)=_
  rw [hh]
  change q.eval (Sum.elim (assignment d x) (p.body.run (TruthCNF.Gate.value (assignment d x))))=_
  rw [ofExpr_eval]
  simp only [finishExpr,Expr.eval,Expr.eval_map]
  have hw : (Sum.elim (assignment d x) (p.body.run (TruthCNF.Gate.value (assignment d x)))) ∘
      Sum.elim (fun j => Sum.inl (Sum.inl (Fin.last s,j))) (fun i => Sum.inr (p.values i))=
      Sum.elim (d s) (values p (assignment d x)) := by
    funext z
    cases z <;> rfl
  rw [hw]
  rfl

def description {s : ℕ} (p : Program (BoolGate (Fin s)) s) (o : Fin s) : ℕ → Fin (width s) → Bool :=
  fun i => if i=s then FiniteThreshold.digits (width s) o.val else rows p i

theorem correct {s : ℕ} (p : Program (BoolGate (Fin s)) s) (o : Fin s) (x : Fin s → Bool) :
    (verifier s).eval (assignment (description p o) x)=p.run (BoolGate.interpret x) o := by
  have hh := UniversalSemantics.encoded p le_rfl (description p o) x (by
    intro i hi
    simp only [description,if_neg (by omega : i≠s)])
  rw [verifier_value,hh.1,hh.2]
  simp only [description,reduceIte,Bool.true_and,select_index]

theorem accepted (s : ℕ) (d : ℕ → Fin (width s) → Bool) (x : Fin s → Bool) :
    (verifier s).eval (assignment d x)=true ↔
      ∃ (p : Program (BoolGate (Fin s)) s) (o : Fin s),
        (∀ i<s,d i=rows p i) ∧ d s=FiniteThreshold.digits (width s) o.val ∧
          p.run (BoolGate.interpret x) o=true := by
  rw [verifier_value,Bool.and_eq_true,selection,valid_program]
  constructor
  · rintro ⟨⟨p,hp⟩,o,ho,hv⟩
    have hh := (UniversalSemantics.encoded p le_rfl d x hp).1
    exact ⟨p,o,hp,ho.symm,by simpa only [hh] using hv⟩
  · rintro ⟨p,o,hp,ho,hv⟩
    have hh := (UniversalSemantics.encoded p le_rfl d x hp).1
    exact ⟨⟨p,hp⟩,o,ho.symm,by simpa only [hh] using hv⟩

theorem cost (s : ℕ) :
    (verifier s).length≤1+s*((2+s+s^2)*(8*width s+15)+5)+s*(4*width s+7)+4 := by
  have hp := build_cost s s le_rfl
  have hq := selector_cost s
  simp only [verifier,expand_length,ofExpr_length,finishExpr,Expr.charge,Expr.charge_map]
  omega

#print axioms correct
#print axioms accepted
#print axioms cost

end Paper7.UniversalOutput
