import Paper7.AlgebraIntegerSeparator
import Paper7.AlgebraParameterHeight
import Paper7.AlgebraMaskBounds

/-! The actual finite integer coefficient substitution matrix of the
ordinary circuit family and an obstruction degree. Its finite row set is
the union of the parameter supports that occur at the given ceiling. -/

namespace Paper7.NativeObstruction

open NativeTopology NativeHeight BalancedFactors MvPolynomial Finset Module Submodule
open scoped BigOperators

variable {J : Type} [Fintype J]

abbrev Columns (J : Type) (k : ℕ) := {a : J→₀ℕ // a.degree≤k}
noncomputable instance (k : ℕ) : Fintype (Columns J k) := (Finsupp.finite_of_degree_le (σ:=J) k).fintype

noncomputable def term {m n : ℕ} (g : Shape m n) (u : J→Fin m→₀ℕ) (a : J→₀ℕ) :=
  a.prod fun j e => (intParam g (u j))^e

noncomputable def active {m n : ℕ} (g : Shape m n) (u : J→Fin m→₀ℕ) (k : ℕ) : Finset (Slot n→₀ℕ) := by
  classical exact univ.biUnion fun a : Columns J k => (term g u a.val).support

abbrev Rows {m : ℕ} (u : J→Fin m→₀ℕ) (T k : ℕ) := (g : Shapes m T) × ↥(active g.2 u k)
noncomputable instance {m : ℕ} (u : J→Fin m→₀ℕ) (T k : ℕ) : Fintype (Rows u T k) := by
  letI := Fintype.ofFinite (Shapes m T)
  unfold Rows; infer_instance

noncomputable def entry {m T k : ℕ} (u : J→Fin m→₀ℕ) (i : Rows u T k) (c : Columns J k) : ℤ :=
  coeff i.2.val (term i.1.2 u c.val)

noncomputable def target {k : ℕ} (z : J→ℤ) (c : Columns J k) : ℤ := c.val.prod fun j e => (z j)^e

theorem height_bound {m T k : ℕ} (u : J→Fin m→₀ℕ) (i : Rows u T k) (a : Columns J k) :
    (entry u i a).natAbs≤2^(k*2^T) := by
  apply (entry_bound i.1.2 u a.val i.2.val).trans
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul a.2 (Nat.pow_le_pow_right (by decide) (by have := i.1.1.isLt; omega))

omit [Fintype J] in
theorem target_binary {k : ℕ} (z : J→ℤ) (h : ∀j,z j=0 ∨ z j=1) (a : Columns J k) :
    (target z a).natAbs≤1 := by
  have pair : ∀i e,(z i)^e=0 ∨ (z i)^e=1 := by
    intro i e
    rcases h i with hi|hi <;> rw [hi]
    · cases e <;> simp
    · simp
  have st (U : Finset J) : (∏i∈U,(z i)^(a.val i))=0 ∨ (∏i∈U,(z i)^(a.val i))=1 := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rcases pair i (a.val i) with h|h <;> simp [prod_insert hi,h,ih]
  rcases st a.val.support with H|H <;> change (∏i∈a.val.support,(z i)^(a.val i)).natAbs≤1 <;> rw [H] <;> decide

theorem as_columns {K : Type} [CommSemiring K] {k : ℕ} (Q : MvPolynomial J K) (hq : Q.totalDegree≤k) :
    Q=∑a:Columns J k,monomial a.val (coeff a.val Q) := by
  classical
  ext m
  simp only [coeff_sum,coeff_monomial]
  by_cases hm : m.degree≤k
  · rw [sum_eq_single (⟨m,hm⟩ : Columns J k)]
    · simp
    · intro a _ ha; exact if_neg (fun he => ha (Subtype.ext he))
    · simp
  · have hz : coeff m Q=0 := notMem_support_iff.mp (fun h => hm ((le_totalDegree h).trans hq))
    rw [hz]
    symm
    apply sum_eq_zero
    intro a _
    rw [if_neg]
    intro he
    exact hm (he ▸ a.property)

omit [Fintype J] in
private theorem term_rat {m n : ℕ} (g : Shape m n) (u : J→Fin m→₀ℕ) (a : J→₀ℕ) (v : ℚ) :
    eval₂Hom C (fun j => parameter g (u j)) (monomial a v) =
      C v*map (Int.castRingHom ℚ) (term g u a) := by
  simp only [coe_eval₂Hom,eval₂_monomial,term,Finsupp.prod,map_prod,map_pow,integer_parameter]

theorem substitution_zero {m T k : ℕ} (u : J→Fin m→₀ℕ) (Q : MvPolynomial J ℚ) (hdegree : Q.totalDegree≤k)
    (all : ∀g : Shapes m T,eval₂Hom C (fun j => parameter g.2 (u j)) Q=0) (i : Rows u T k) :
    ∑a : Columns J k,coeff a.val Q*(entry u i a:ℚ)=0 := by
  have h := congrArg (coeff i.2.val) (all i.1)
  conv_lhs at h => rw [as_columns Q hdegree]
  simp only [map_sum,coeff_sum,term_rat,coeff_C_mul,coeff_map,coeff_zero] at h
  exact h

theorem target_value {k : ℕ} (z : J→ℤ) (Q : MvPolynomial J ℚ) (hq : Q.totalDegree≤k) :
    eval (fun j => (z j:ℚ)) Q=∑a:Columns J k,coeff a.val Q*(target z a:ℚ) := by
  conv_lhs => rw [as_columns Q hq]
  simp [target,map_sum,eval_monomial,Finsupp.prod]

theorem outside_span {m T k : ℕ} (u : J→Fin m→₀ℕ) (z : J→ℤ) (P : MvPolynomial J ℂ)
    (deg : P.totalDegree≤k) (vanish : ∀y∈coordinateOutputs ℂ m T u,eval y P=0) (nz : eval (fun j => (z j:ℂ)) P≠0) :
    (fun a : Columns J k => (target z a:ℚ))∉span ℚ (Set.range (fun (i : Rows u T k) a => (entry u i a:ℚ))) := by
  obtain ⟨Q,hQ,hval,all⟩ := rational_separator u z P vanish nz
  have hd := hQ.trans deg
  let l : (Columns J k→ℚ) →ₗ[ℚ] ℚ := ∑a,coeff a.val Q • LinearMap.proj (R:=ℚ) (φ:=fun _:Columns J k => ℚ) a
  have hl (v : Columns J k→ℚ) : l v=∑a,coeff a.val Q*v a := by simp [l,LinearMap.sum_apply,smul_eq_mul]
  have cap : span ℚ (Set.range (fun (i : Rows u T k) a => (entry u i a:ℚ)))≤LinearMap.ker l := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change l _=0
    rw [hl]; exact substitution_zero u Q hd all i
  intro h
  apply hval
  rw [target_value z Q hd,←hl]
  exact cap h

#print axioms height_bound
#print axioms as_columns
#print axioms substitution_zero
#print axioms outside_span

end Paper7.NativeObstruction
