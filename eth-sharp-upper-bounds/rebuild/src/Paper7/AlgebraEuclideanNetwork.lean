import Paper7.AlgebraEuclideanSupply
import Paper7.AlgebraSmithMatrices
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Eval

/-! Concrete coefficients, local contractions of independent wires, and actual
matrix-rank preparation. The only price assumptions are stated in `Prices`. -/

namespace Paper7.EuclideanCuts

open Finset
open scoped BigOperators Matrix

abbrev Labels {E : Type*} (q : E → ℕ) := (e : E) → Bool → Fin (q e)
abbrev Tensor {E : Type*} (q : E → ℕ) (K : Type*) := Labels q → K
abbrev Local {I S : Type*} (n : I → ℕ) (owner : I → Bool → S) (s : S) :=
  (i : I) → (b : Bool) → owner i b=s → Fin (n i)

/-- Vanishing-polynomial definition of affine Zariski closure at the coefficient format. -/
def Border {I K : Type*} [Field K] (A : Set (I → K)) (T : I → K) : Prop :=
  ∀ f : MvPolynomial I K, (∀ x ∈ A, MvPolynomial.eval x f=0) → MvPolynomial.eval T f=0

/-- One label per physical edge, shared by its two ends; the edge registers
are mutually independent. The terminal legs carry all incident labels individually. -/
def wireTensor {E K : Type*} [Fintype E] [CommSemiring K] (q : E → ℕ) : Tensor q K :=
  fun x => ∏ e, if x e false=x e true then 1 else 0

/-- Local arrays evaluate on their own incident internal and external wire ends. -/
noncomputable def contraction {E S J K : Type*} [Fintype S] [Fintype J] [DecidableEq J] [CommSemiring K]
    (q : E → ℕ) (n : J → ℕ) (owner : E → Bool → S) (endpt : J → Bool → S)
    (F : (s : S) → Local q owner s → Local n endpt s → K) : Tensor q K :=
  fun x => ∑ y : (j : J) → Fin (n j), ∏ s, F s (fun e b _ => x e b) (fun j _ _ => y j)

noncomputable def logDim (n : ℕ) : ℝ := Real.logb 2 n

/-- Fixed-output consequences of the external finite Euclidean price theorem.
`route` is the general local contraction law for any finite network and arbitrary
local arrays. `wires` is normalization on a product of independent identity wires.
All four laws concern one common normalized spectral value at the terminal sites. -/
structure Prices (E K : Type*) [Fintype E] [DecidableEq E] [Field K] (δ : ℝ) where
  value : (q : E → ℕ) → Tensor q K → ℝ
  ordinary : ∀ (q : E → ℕ) (J : Type) [Fintype J] (Y : J → Tensor q K),
    value q (∑ j,Y j) ≤ ∑ j,value q (Y j)
  closed : ∀ (q : E → ℕ) (A : Set (Tensor q K)) (T : Tensor q K) (C : ℝ),
    Border A T → (∀ Y ∈ A, value q Y ≤ C) → value q T ≤ C
  wires : ∀ (q : E → ℕ) (_ : ∀ e, 1 ≤ q e),
    value q (wireTensor q) = (2:ℝ)^((2*(∑ e,logDim (q e)))/δ)
  route : ∀ (q : E → ℕ) (_ : ∀ e, 1≤q e) (S J : Type) [Fintype S] [Fintype J] [DecidableEq J]
    (n : J → ℕ) (_ : ∀ j, 1≤n j) (owner : E → Bool → S) (endpt : J → Bool → S)
    (loc : S → Space E) (F : (s : S) → Local q owner s → Local n endpt s → K),
    value q (contraction q n owner endpt F) ≤ (2:ℝ)^((
      (∑ e, logDim (q e)*(dist (site e false) (loc (owner e false))+
                             dist (site e true) (loc (owner e true))))+
      ∑ j, dist (loc (endpt j false)) (loc (endpt j true))*logDim (n j))/δ)

/-- Rank gives an actual factorization of any rectangular matrix through `Fin R`,
including rectangular, empty, and zero-rank cases. -/
theorem rank_factors {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (M : Matrix I J K) (R : ℕ) (h : M.rank≤R) :
    ∃ (L : Matrix I (Fin R) K) (U : Matrix (Fin R) J K), L*U=M := by
  classical
  let C := Submodule.span K (Set.range M.col)
  let B := Module.finBasisOfFinrankEq K C M.rank_eq_finrank_span_cols.symm
  let col (j : J) : C := ⟨M.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  let L : Matrix I (Fin M.rank) K := fun i k => (B k).1 i
  let U : Matrix (Fin M.rank) J K := fun k j => B.repr (col j) k
  have he : L*U=M := by
    ext i j
    have hh := congrArg (fun x : C => x.1 i) (B.sum_repr (col j))
    change (↑(∑ k,B.repr (col j) k • B k) : I → K) i=M i j at hh
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] at hh
    simpa only [L,U,Matrix.mul_apply,mul_comm] using hh
  let D := AlgebraCapacity.includeM (R:=K) (Fin.castLEEmb h)
  refine ⟨L*Dᵀ,D*U,?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Dᵀ,AlgebraCapacity.select_inject,Matrix.one_mul,he]

variable {V E K : Type*} [Fintype E] [DecidableEq E] [Field K]

noncomputable instance localFintype (q : E → ℕ) (owner : E → Bool → Bool) (s : Bool) :
    Fintype (Local q owner s) := by classical unfold Local; infer_instance

def cutOwner (p : E → Bool → V) (c : V → Bool) := fun e b => c (p e b)

def splitLabels (q : E → ℕ) (o : E → Bool → Bool) (l : Local q o true) (r : Local q o false) : Labels q :=
  fun e b => if h : o e b=true then l e b h else r e b (by simpa using h)

def cutMatrix (q : E → ℕ) (o : E → Bool → Bool) (Y : Tensor q K) :
    Matrix (Local q o true) (Local q o false) K := fun l r => Y (splitLabels q o l r)

private def factorsLocal (q : E → ℕ) (o : E → Bool → Bool) (R : ℕ)
    (L : Matrix (Local q o true) (Fin R) K) (U : Matrix (Fin R) (Local q o false) K) :
    (s : Bool) → Local q o s → Local (fun _ : Unit => R) (fun _ b => b) s → K
  | false,x,y => U (y () false rfl) x
  | true,x,y => L x (y () true rfl)

/-- Each rank decomposition is precisely a contraction at two suppliers with one common wire. -/
theorem cut_preparation (q : E → ℕ) (o : E → Bool → Bool) (Y : Tensor q K)
    (R : ℕ) (hr : (cutMatrix q o Y).rank ≤ R) :
    ∃ F : (s : Bool) → Local q o s → Local (fun _ : Unit => R) (fun _ b => b) s → K,
      contraction q (fun _ : Unit => R) o (fun _ b => b) F=Y := by
  classical
  obtain ⟨L,U,hLU⟩ := rank_factors (cutMatrix q o Y) R hr
  refine ⟨factorsLocal q o R L U,?_⟩
  funext x
  let l : Local q o true := fun e b _ => x e b
  let r : Local q o false := fun e b _ => x e b
  have hsplit : splitLabels q o l r=x := by funext e b; simp [splitLabels,l,r]
  have hh := congrFun (congrFun hLU l) r
  rw [Matrix.mul_apply,cutMatrix,hsplit] at hh
  apply Eq.trans _ hh
  unfold contraction
  apply Fintype.sum_equiv (Equiv.funUnique Unit (Fin R))
  intro y
  simp [factorsLocal,l,r,mul_comm]

/-- Individual geometric saving for any genuine rank-bounded flattening. -/
theorem cut_value {δ : ℝ} (P : Prices E K δ) (hd : 0<δ) (p : E → Bool → V)
    (q : E → ℕ) (hq : ∀ e,1≤q e) (hW : 0<∑ e,logDim (q e)) (c : V → Bool)
    (Y : Tensor q K) (R : ℕ) (hR : 1≤R) (hr : (cutMatrix q (cutOwner p c) Y).rank≤R) :
    P.value q Y ≤ (2:ℝ)^((2*(∑ e,logDim (q e)) -
      (max (magnitude p c (fun e => logDim (q e))-logDim R) 0)^2/(∑ e,logDim (q e)))/δ) := by
  have hlog (u : ℕ) (hu : 1≤u) : 0≤logDim u := Real.logb_nonneg (by norm_num) (by exact_mod_cast hu)
  obtain ⟨z,hz⟩ := two_suppliers p c (fun e => logDim (q e)) (fun e => hlog _ (hq e)) hW _ (hlog _ hR)
  obtain ⟨F,hF⟩ := cut_preparation q (cutOwner p c) Y R hr
  have routed := P.route q hq Bool Unit (fun _ => R) (fun _ => hR) (cutOwner p c)
    (fun _ b => b) (fun s => supplier s z) F
  rw [hF] at routed
  apply routed.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_div_of_nonneg_right _ hd.le
  simpa [transport,cutOwner,dist_comm (supplier false z) (supplier true z)] using hz

#print axioms rank_factors
#print axioms cut_preparation
#print axioms cut_value

end Paper7.EuclideanCuts
