import Paper7.AlgebraInnerRank

/-! Actual Kronecker powers indexed by independent tuples. Split
factorizations tensor on the nose, with exact surviving diagonal count. -/

namespace Paper7.CanonicalLift

open AlgebraCapacity Filtered
open scoped BigOperators Matrix

variable {R K I J Z : Type*} [CommRing R] [Field K] [Fintype I] [Fintype J] [Fintype Z]

def tensorPower (n : ℕ) (A : Matrix I J R) : Matrix (Fin n→I) (Fin n→J) R :=
  fun x y => ∏ k, A (x k) (y k)

omit [Fintype I] [Fintype Z] in
theorem tensor_mul (n : ℕ) (A : Matrix I J R) (B : Matrix J Z R) :
    tensorPower n (A*B)=tensorPower n A*tensorPower n B := by
  classical
  ext x y
  simp only [tensorPower,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [Fintype I] in
theorem tensor_diag [DecidableEq I] (n : ℕ) (w : I→R) :
    tensorPower n (Matrix.diagonal w)=Matrix.diagonal (fun x => ∏ k, w (x k)) := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [tensorPower]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

omit [Fintype I] in
theorem tensor_one [DecidableEq I] (n : ℕ) :
    tensorPower n (1 : Matrix I I R)=1 := by
  have hh := tensor_diag (R:=R) n (fun _ : I => (1:R))
  simpa only [Finset.prod_const_one,Matrix.diagonal_one] using hh

theorem split_iff [DecidableEq Z] (A : Matrix I Z R) (B : Matrix Z J R)
    (Ai : Matrix Z I R) (Bi : Matrix J Z R) (ha : Ai*A=1) (hb : B*Bi=1)
    (D : Matrix Z Z R) {h : ℕ} : Factors (A*D*B) h ↔ Factors D h := by
  constructor
  · rintro ⟨L,U,he⟩
    refine ⟨Ai*L,U*Bi,?_⟩
    calc
      _=Ai*(A*D*B)*Bi := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha,Matrix.one_mul,Matrix.mul_assoc,hb,Matrix.mul_one]
      _=_ := by rw [he]; simp [Matrix.mul_assoc]
  · rintro ⟨L,U,rfl⟩
    exact ⟨A*L,U*B,by simp [Matrix.mul_assoc]⟩

theorem arbitrary_diagonal [DecidableEq I] [IsPrincipalIdealRing R] (φ : R→+*K)
    (detect : ∀x, φ x≠0 → IsUnit x) (w : I→R) :
    IsLeast {h | Factors (Matrix.diagonal w) h} (Nat.card {i // w i≠0}) := by
  classical
  let e := Fintype.equivFin I
  let w' (i : Fin (Fintype.card I)) := w (e.symm i)
  have he : ∀{h}, Factors (Matrix.diagonal w) h ↔ Factors (Matrix.diagonal w') h := by
    intro h
    constructor
    · rintro ⟨L,U,hm⟩
      refine ⟨fun i j => L (e.symm i) j,fun i j => U i (e.symm j),?_⟩
      ext i j
      have hx := congrFun (congrFun hm (e.symm i)) (e.symm j)
      simpa only [Matrix.diagonal_apply_eq,Matrix.diagonal_apply,Equiv.apply_eq_iff_eq,w',Matrix.mul_apply] using hx
    · rintro ⟨L,U,hm⟩
      refine ⟨fun i j => L (e i) j,fun i j => U i (e j),?_⟩
      ext i j
      have hx := congrFun (congrFun hm (e i)) (e j)
      simpa only [Matrix.diagonal_apply,Equiv.apply_eq_iff_eq,w',Equiv.symm_apply_apply,Matrix.mul_apply] using hx
  have hf : {h | Factors (Matrix.diagonal w) h}={h | Factors (Matrix.diagonal w') h} := Set.ext fun _ => he
  have hc : Nat.card {i // w' i≠0}=Nat.card {i // w i≠0} := Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))
  rw [hf,←hc]
  exact diagonal_least φ detect w'

theorem tensor_rank [DecidableEq Z] [IsPrincipalIdealRing R] (φ : R→+*K)
    (detect : ∀x, φ x≠0 → IsUnit x) (n : ℕ) (M : Matrix I J R)
    (A : Matrix I Z R) (B : Matrix Z J R) (Ai : Matrix Z I R) (Bi : Matrix J Z R)
    (ha : Ai*A=1) (hb : B*Bi=1) (w : Z→R) (hm : M=A*Matrix.diagonal w*B) :
    IsLeast {h | Factors (tensorPower n M) h} (Nat.card {z : Fin n→Z // (∏i,w (z i))≠0}) := by
  classical
  have hr := arbitrary_diagonal φ detect (fun z : Fin n→Z => ∏i,w (z i))
  have ha' : tensorPower n Ai*tensorPower n A=1 := by rw [←tensor_mul,ha,tensor_one]
  have hb' : tensorPower n B*tensorPower n Bi=1 := by rw [←tensor_mul,hb,tensor_one]
  have he : {h | Factors (tensorPower n M) h}={h | Factors (Matrix.diagonal (fun z : Fin n→Z => ∏i,w (z i))) h} := by
    ext h
    rw [hm,tensor_mul,tensor_mul,tensor_diag]
    exact split_iff _ _ _ _ ha' hb' _
  exact he ▸ hr

#print axioms tensor_mul
#print axioms tensor_diag
#print axioms tensor_rank

end Paper7.CanonicalLift
