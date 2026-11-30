import Paper7.AlgebraObstructionMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Original packet-and-group coefficient extraction. Exponents belong
to target packet-group factors, and each monomial measurement is evaluated
only on the bits of its own source group. All local assignments are summed
inside the child contractions. -/

namespace Paper7.NativePacketSum

open MvPolynomial Finset NativeObstruction
open scoped BigOperators

variable {G B R : Type} [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B] [CommSemiring R]
variable {W : G→Type} [∀g,Fintype (W g)] {I : B→Type} [∀b,Fintype (I b)]

noncomputable def localProduct {U : Type} [Fintype U] (owner : U→G) (factor : (i : U)→W (owner i)→R)
    (g : G) (x : W g) : R := by
  classical exact ∏i,if h : owner i=g then factor i (h.symm ▸ x) else 1

omit [(g : G) → Fintype (W g)] in
private theorem grouped {U : Type} [Fintype U] (owner : U→G) (factor : (i : U)→W (owner i)→R) (x : (g : G)→W g) :
    ∏g,localProduct owner factor g (x g)=∏i,factor i (x (owner i)) := by
  classical
  simp only [localProduct]
  rw [prod_comm]
  apply prod_congr rfl; intro i _
  rw [prod_eq_single (owner i)]
  · simp
  · intro j _ hj; rw [dif_neg hj.symm]
  · simp

noncomputable def affine {I : Type} [Fintype I] (v : R) (c : I→R) : MvPolynomial I R :=
  C v+∑i,C (c i)*X i

noncomputable def literal {I A : Type} [CommRing A] (b : Bool) (P : MvPolynomial I A) : MvPolynomial I A :=
  if b then P else 1-P

theorem affine_degree {I : Type} [Fintype I] (v : R) (c : I→R) : (affine v c).totalDegree≤1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) _)
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_monomial_le _ (1:R)).trans
  simp

abbrev Pick (I : B→Type) (cap : ℕ) := (b : B)→Columns (I b) cap

def totalDegreeOf (β : Pick I k) := ∑b,(β b).val.degree

noncomputable def powers {A : Type} [Fintype A] (exp : A→₀ℕ) (v : A→R) := ∏i,(v i)^(exp i)

private theorem evaluated {A : Type} [Fintype A] (P : MvPolynomial A R) (c : A→R) (d : ℕ) (h : P.totalDegree≤d) :
    eval c P=∑a:Columns A d,coeff a.val P*powers a.val c := by
  conv_lhs => rw [as_columns P h]
  simp only [map_sum,eval_monomial,powers]
  apply sum_congr rfl
  intro a _
  congr 1
  exact Finsupp.prod_fintype a.val (fun i n => (c i)^n) (fun _ => pow_zero _)

private def ownerMode (s : (b : B)→I b→G) (i : Σb,I b) := s i.1 i.2

noncomputable def child (t : B→G) (s : (b : B)→I b→G) (r : (b : B)→W (t b)→MvPolynomial (I b) R)
    (v : (b : B)→(i : I b)→W (s b i)→R) (old : (g : G)→W g→R) (β : Pick I k) (g : G) : R :=
  ∑x:W g,old g x*localProduct t (fun b y => coeff (β b).val (r b y)) g x*
    localProduct (ownerMode s) (fun i y => (v i.1 i.2 y)^((β i.1).val i.2)) g x

omit [DecidableEq B] in
private theorem fixed (t : B→G) (s : (b : B)→I b→G) (r : (b : B)→W (t b)→MvPolynomial (I b) R)
    (v : (b : B)→(i : I b)→W (s b i)→R) (old : (g : G)→W g→R) (β : Pick I k) :
    (∏g,child t s r v old β g)=
      ∑x : (g:G)→W g,(∏g,old g (x g))*∏b,coeff (β b).val (r b (x (t b)))*
        powers (β b).val (fun i => v b i (x (s b i))) := by
  classical
  unfold child
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x hx
  rw [prod_mul_distrib,prod_mul_distrib,grouped,grouped,prod_mul_distrib]
  simp only [ownerMode,powers,Fintype.prod_sigma,mul_assoc]

/-- Retain precisely the global ordinary-degree ceiling, with the sharper
local ceilings automatically giving zero coefficients. Old vertex entries
may be arbitrary functions of their group's real bits. -/
theorem exact (t : B→G) (s : (b : B)→I b→G) (r : (b : B)→W (t b)→MvPolynomial (I b) R)
    (v : (b : B)→(i : I b)→W (s b i)→R) (old : (g : G)→W g→R)
    (nr : B→ℕ) (hr : ∀b x,(r b x).totalDegree≤nr b) (M : ℕ) (rows : (∑b,nr b)≤M) :
    (∑x : (g:G)→W g,(∏g,old g (x g))*∏b,eval (fun i => v b i (x (s b i))) (r b (x (t b))))=
      ∑β:Pick I M,if totalDegreeOf β≤M then ∏g,child t s r v old β g else 0 := by
  classical
  have cb (b:B) : nr b≤M := (single_le_sum (fun i _ => Nat.zero_le (nr i)) (mem_univ b)).trans rows
  have noTerm (x:(g:G)→W g) (β:Pick I M) (high : ¬totalDegreeOf β≤M) :
      (∏g,old g (x g))*∏b,coeff (β b).val (r b (x (t b)))*powers (β b).val (fun i => v b i (x (s b i)))=0 := by
    have some : ∃b,nr b<(β b).val.degree := by
      by_contra! hn
      exact high ((sum_le_sum (fun i _ => hn i)).trans rows)
    obtain ⟨b,hb⟩ := some
    have z : coeff (β b).val (r b (x (t b)))=0 := notMem_support_iff.mp (fun h => (hb.not_ge ((le_totalDegree h).trans (hr _ _))))
    rw [prod_eq_zero (mem_univ b) (by rw [z,zero_mul]),mul_zero]
  simp_rw [fixed]
  have exchange (β : Pick I M) (F : ((g:G)→W g)→R) :
      (if totalDegreeOf β≤M then ∑x,F x else 0)=∑x,if totalDegreeOf β≤M then F x else 0 := by
    by_cases h : totalDegreeOf β≤M <;> simp [h]
  simp_rw [exchange]
  rw [sum_comm (s:=(univ:Finset (Pick I M)))]
  apply sum_congr rfl
  intro x _
  simp_rw [evaluated (r _ _) _ M ((hr _ _).trans (cb _))]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro β _
  by_cases hb : totalDegreeOf β≤M
  · simp [hb]
  · simp [hb,noTerm _ _ hb]

#print axioms grouped
#print axioms exact

end Paper7.NativePacketSum
