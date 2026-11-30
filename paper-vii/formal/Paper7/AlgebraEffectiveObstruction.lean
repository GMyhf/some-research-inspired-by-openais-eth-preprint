import Paper7.AlgebraObstructionCount
import Paper7.AlgebraCofactor
import Paper7.AlgebraNativeBorder

/-! An explicit height and precision ceiling for an actual integer
coefficient test on all circuits of a fixed gate budget. -/

namespace Paper7.NativeObstruction

open NativeTopology NativeHeight BalancedFactors MvPolynomial Finset Submodule Module
open scoped BigOperators

variable {J : Type} [Fintype J] {m T k : ℕ}

noncomputable def matrixRank (u : J→Fin m→₀ℕ) (T k : ℕ) :=
  finrank ℚ (span ℚ (Set.range (fun (i : Rows u T k) (a : Columns J k) => (entry u i a:ℚ))))

omit [Fintype J] in
private theorem int_monomial {n : ℕ} (g : Shape m n) (u : J→Fin m→₀ℕ) (a : Columns J k) (w : ℤ) :
    eval₂Hom C (fun j => intParam g (u j)) (monomial a.val w)=C w*term g u a.val := by
  rw [coe_eval₂Hom,eval₂_monomial]; rfl

omit [Fintype J] in
private theorem pull_int {I : Type} (t : I→ℂ) (v : J→MvPolynomial I ℤ) (P : MvPolynomial J ℤ) :
    aeval t (eval₂Hom C v P)=aeval (fun j => aeval t (v j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h h' => simp only [map_add,h,h']
  | mul_X P j h => simp only [map_mul,eval₂Hom_X',aeval_X,h]

private theorem int_parameter_eval {n : ℕ} (g : Shape m n) (v : Fin m→₀ℕ) (θ : Slot n→ℂ) :
    aeval θ (parameter g v)=aeval θ (intParam g v) := by
  rw [←integer_parameter]
  change eval₂ (algebraMap ℚ ℂ) θ (map (Int.castRingHom ℚ) _)=eval₂ (algebraMap ℤ ℂ) θ _
  rw [eval₂_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)=algebraMap ℤ ℂ from Subsingleton.elim _ _]

/-- The actual row rank of the finite circuit-substitution matrix controls
an integer separator of the given degree and the valuation of its value.
The target coordinates can be any zeros and ones. -/
theorem effective (u : J→Fin m→₀ℕ) (z : J→ℤ) (binary : ∀j,z j=0 ∨ z j=1)
    (P : MvPolynomial J ℂ) (degree : P.totalDegree≤k)
    (vanish : ∀y∈coordinateOutputs ℂ m T u,eval y P=0) (nonzero : eval (fun j => (z j:ℂ)) P≠0) :
    ∃A : MvPolynomial J ℤ,A.totalDegree≤k ∧ (∀y∈coordinateOutputs ℂ m T u,aeval y A=0) ∧ eval z A≠0 ∧
      matrixRank u T k < (Fintype.card J+k).choose k ∧
      (padicValInt 2 (eval z A):ℝ)≤(matrixRank u T k:ℝ)*(k*2^T:ℕ)+
        ((matrixRank u T k+1:ℕ):ℝ)/2*Real.logb 2 (matrixRank u T k+1:ℕ) := by
  classical
  obtain ⟨r,c,w,hr,hrlt,rows,nz,hv⟩ := NativeMinor.certificate (entry u : Rows u T k→Columns J k→ℤ) (target z) (k*2^T)
    (outside_span u z P degree vanish nonzero) (height_bound u) (target_binary z binary)
  have rr : r=matrixRank u T k := hr
  let A := ∑j,monomial (c j).val (w j)
  have evalZ : eval z A=∑j,w j*target z (c j) := by simp [A,target,eval_monomial]
  have subInt (g : Shapes m T) : eval₂Hom C (fun j => intParam g.2 (u j)) A=0 := by
    ext t
    change coeff t (eval₂Hom C (fun j => intParam g.2 (u j)) (∑j,monomial (c j).val (w j)))=coeff t 0
    simp only [map_sum,coeff_sum,int_monomial,coeff_C_mul,coeff_zero]
    by_cases ht : t∈active g.2 u k
    · exact rows ⟨g,⟨t,ht⟩⟩
    · apply sum_eq_zero
      intro j _
      rw [notMem_support_iff.mp (show t∉(term g.2 u (c j).val).support from fun h => ht
        (mem_biUnion.mpr ⟨c j,mem_univ _,h⟩)),mul_zero]
  refine ⟨A,totalDegree_finsetSum_le (fun j _ => (totalDegree_monomial_le _ _).trans (c j).property),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨g,θ,hy⟩ := (parameterized u).mp hy
    have hy' : y=fun j => aeval θ (intParam g.2 (u j)) := funext (fun j => (hy j).trans (int_parameter_eval _ _ _))
    rw [hy',←pull_int,subInt,map_zero]
  · rwa [evalZ]
  · rwa [←rr,←columns_card]
  · rwa [evalZ,←rr]

/-- Equation (7) directly bounds the precision of every actual rational
circuit approximation, independently of all poles of its constants. -/
theorem effective_precision (u : J→Fin m→₀ℕ) (z : J→ℤ) (binary : ∀j,z j=0 ∨ z j=1)
    (P : MvPolynomial J ℂ) (degree : P.totalDegree≤k)
    (vanish : ∀y∈coordinateOutputs ℂ m T u,eval y P=0) (nonzero : eval (fun j => (z j:ℂ)) P≠0)
    (p : ℕ) (y : J→ℚ) (hy : y∈coordinateOutputs ℚ m T u) (agree : ∀j,Congruent (y j) (z j:ℚ) p) :
    (p:ℝ)≤(matrixRank u T k:ℝ)*(k*2^T:ℕ)+
      ((matrixRank u T k+1:ℕ):ℝ)/2*Real.logb 2 (matrixRank u T k+1:ℕ) := by
  obtain ⟨A,_,hA,hn,_,height⟩ := effective u z binary P degree vanish nonzero
  apply le_trans _ height
  exact_mod_cast separator_ceiling u z A hn hA p y hy agree

#print axioms effective
#print axioms effective_precision

end Paper7.NativeObstruction
