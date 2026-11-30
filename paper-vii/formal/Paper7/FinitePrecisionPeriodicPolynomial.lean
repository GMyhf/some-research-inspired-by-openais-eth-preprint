import Paper7.FinitePrecisionRationalContinuity
import Paper7.FinitePrecisionBinomialPolynomial
import Paper7.AlgebraPermissionModularWord

/-! Every bounded-residue observation has an integral-valued rational
polynomial on the whole odd localization, of degree below 2^c*q. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision FinitePrecision
open scoped BigOperators

theorem periodic_natural (c q : ℕ) (hq : 0<q) (f : Word c→Word q) :
    ∃P : MvPolynomial Unit ℚ,P.totalDegree ≤ 2^c*q-1 ∧
      ∀n : ℕ,∃z : ℤ,eval (fun _ : Unit=>(n:ℚ)) P=(z:ℚ) ∧ (z:Word q)=f (n:Word c) := by
  cases c with
  | zero=>
    refine ⟨C ((f 0).val : ℚ),by simp,fun n=>⟨((f 0).val : ℤ),?_,?_⟩⟩
    · simp
    · have e : (n : Word 0)=0 := by change (n : ZMod 1)=0;exact Subsingleton.elim _ _
      simp only [e,Int.cast_natCast,ZMod.natCast_zmod_val]
  | succ c=>
    let D:=PermissionModularWord.cutoff c q
    let a:=PermissionModularWord.differences c q f
    refine ⟨newtonPolynomial D a,newton_degree D a,fun n=>?_⟩
    refine ⟨∑j∈Finset.range (D+1),a j*(n.choose j : ℤ),newton_eval D a n,?_⟩
    have e := PermissionModularWord.newton c q hq f n
    simpa only [PermissionModularPolynomial.function,Polynomial.coeff_one_add_X_pow] using e

theorem natural_approximation (w : ℕ) (z : Base) :
    ∃n : ℕ,∀v,v≤w → reduce v (n:Base)=reduce v z := by
  let n:=(reduce w z).val
  have e : reduce w (n:Base)=reduce w z := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  refine ⟨n,fun v hv=>?_⟩
  rw [←reduce_narrow hv (n:Base),e,reduce_narrow]

theorem periodic_integral (c q : ℕ) (hq : 0<q) (f : Word c→Word q) :
    ∃P : MvPolynomial Unit ℚ,P.totalDegree ≤ 2^c*q-1 ∧
      ∀z : Base,∃v : Base,eval (fun _ : Unit=>rationalMap z) P=rationalMap v ∧
        reduce q v=f (reduce c z) := by
  obtain ⟨P,hP,eP⟩ := periodic_natural c q hq f
  obtain ⟨a,ha⟩ := rational_close P
  refine ⟨P,hP,fun z=>?_⟩
  obtain ⟨n,hn⟩ := natural_approximation (q+a+c) z
  obtain ⟨u,hu⟩ := ha q (fun _ : Unit=>z) (fun _ : Unit=>(n:Base))
    (fun _=>(hn (q+a) (Nat.le_add_right _ _)).symm)
  obtain ⟨k,ek,rk⟩ := eP n
  simp only [map_natCast,ek] at hu
  refine ⟨(k:Base)+(2:Base)^q*u,?_,?_⟩
  · rw [map_add,map_intCast]
    linear_combination hu
  · rw [map_add,map_intCast,(reduce_zero_iff q _).mpr (dvd_mul_right _ _),add_zero,rk]
    apply congrArg f
    have e := hn c (Nat.le_add_left _ _)
    simpa only [map_natCast] using e

#print axioms periodic_natural
#print axioms periodic_integral

end Paper7.CorrelatedDegree
