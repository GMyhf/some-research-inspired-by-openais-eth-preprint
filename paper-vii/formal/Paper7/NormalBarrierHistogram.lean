import Paper7.NormalBarrierCodes
import Paper7.NormalBarrierFingerprint
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra

/-! A real truncated polynomial-ring contraction and all of its
binary coordinates. Original witness wires and their owners stay in
place; folding the full coefficient vector computes each bucket parity. -/

noncomputable section
namespace Paper7.NormalBarrier.Isolation
open scoped BigOperators Polynomial
open Fingerprint
open Polynomial

abbrev Bit := ZMod 2
abbrev modulus (ℓ:ℕ) := (Polynomial.X:Polynomial Bit)^ℓ
abbrev Trunc (ℓ:ℕ) := AdjoinRoot (modulus ℓ)

def generator (ℓ:ℕ) : Trunc ℓ := AdjoinRoot.mk (modulus ℓ) Polynomial.X
noncomputable def coordinate {ℓ:ℕ} (x:Trunc ℓ) (j:ℕ) := (AdjoinRoot.modByMonicHom (monic_X_pow ℓ) x).coeff j

theorem coordinate_sum {ℓ:ℕ} {I:Type*} (s:Finset I) (f:I→Trunc ℓ) (j:ℕ) :
    coordinate (∑i∈s,f i) j=∑i∈s,coordinate (f i) j := by
  simp [coordinate,Polynomial.finset_sum_coeff]

theorem coordinate_power {ℓ k:ℕ} (hk:k<ℓ) (j:ℕ) :
    coordinate (generator ℓ^k) j=if j=k then 1 else 0 := by
  unfold generator coordinate
  rw [←map_pow,AdjoinRoot.modByMonicHom_mk]
  rw [(modByMonic_eq_self_iff (monic_X_pow ℓ)).mpr (by simpa [modulus] using hk),coeff_X_pow]

variable {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}

noncomputable def rootVector (H:Host E S w) (p:ℕ) : Trunc (width w p) :=
  contract H (fun i => generator (width w p)^(2^i.val%p))

theorem root_vector (H:Host E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) (p:ℕ) :
    rootVector H p=∑A∈W,generator (width w p)^exponent p A := by
  let ℓ := width w p
  letI : Nontrivial (Trunc ℓ) := AdjoinRoot.nontrivial _ (by
    have h : ℓ≠0 := by dsimp [ℓ,width]; omega
    simpa [modulus] using h)
  letI : CharP (Trunc ℓ) 2 := charP_of_injective_ringHom (AdjoinRoot.of (modulus ℓ)).injective 2
  change contract H (fun i => generator ℓ^(2^i.val%p))=_
  rw [owner_fingerprint H W odd no]
  simp only [polynomial,map_sum,map_prod,MvPolynomial.eval_X,←Finset.prod_pow_eq_pow_sum,exponent]
  rfl

theorem root_coordinate (H:Host E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) {p:ℕ} (pos:0<p) (j:ℕ) :
    coordinate (rootVector H p) j=∑A∈W,if j=exponent p A then 1 else 0 := by
  rw [root_vector H W odd no,coordinate_sum]
  exact Finset.sum_congr rfl fun A _ => coordinate_power (exponent_lt pos A) j

noncomputable def fold {ℓ:ℕ} (v:Trunc ℓ) (p r:ℕ) : Bit :=
  ∑j∈Finset.range ℓ,if j%p=r then coordinate v j else 0

def fiber (W:Finset (Finset (Fin w))) (p r:ℕ) := W.filter (fun A => code A%p=r)

omit [Fintype E] [Fintype S] [DecidableEq S] in
theorem sum_fold_single {p:ℕ} (pos:0<p) (r:ℕ) (A:Finset (Fin w)) :
    (∑j∈Finset.range (width w p),if j%p=r then (if j=exponent p A then (1:Bit) else 0) else 0)=
      if code A%p=r then 1 else 0 := by
  rw [Finset.sum_eq_single (exponent p A)]
  · simp [exponent_mod]
  · intro j _ ne; simp [ne]
  · intro miss; exact (miss (Finset.mem_range.mpr (exponent_lt pos A))).elim

theorem root_bucket (H:Host E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) {p:ℕ} (pos:0<p) (r:ℕ) :
    fold (rootVector H p) p r=((fiber W p r).card:Bit) := by
  unfold fold
  simp_rw [root_coordinate H W odd no pos]
  have split (j:ℕ) : (if j%p=r then (∑A∈W,if j=exponent p A then (1:Bit) else 0) else 0)=
      ∑A∈W,if j%p=r then (if j=exponent p A then (1:Bit) else 0) else 0 := by
    by_cases eq:j%p=r <;> simp [eq]
  simp_rw [split]
  rw [Finset.sum_comm]
  simp_rw [sum_fold_single pos]
  simp [fiber]

end Paper7.NormalBarrier.Isolation

#print axioms Paper7.NormalBarrier.Isolation.root_vector
#print axioms Paper7.NormalBarrier.Isolation.root_bucket
