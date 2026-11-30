import Paper7.NormalBarrierOwnedLocals
import Paper7.NormalBarrierBuckets

/-! All coordinates of the original truncated root, now including
private original witness bits in the actual local weighted sums. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedIsolation
open scoped BigOperators Polynomial Classical
open Polynomial Isolation OwnedLocals

variable {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}

noncomputable def rootVector (H:Model E S w) (p:ℕ) : Trunc (width w p) :=
  contract H (fun i => generator (width w p)^(2^i.val%p))

theorem root_vector (H:Model E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) (p:ℕ) :
    rootVector H p=∑A∈W,generator (width w p)^exponent p A := by
  let ℓ := width w p
  letI : Nontrivial (Trunc ℓ) := AdjoinRoot.nontrivial _ (by
    have h : ℓ≠0 := by dsimp [ℓ,width]; omega
    simpa [modulus] using h)
  letI : CharP (Trunc ℓ) 2 := charP_of_injective_ringHom (AdjoinRoot.of (modulus ℓ)).injective 2
  change contract H (fun i => generator ℓ^(2^i.val%p))=_
  rw [fingerprint H W odd no]
  simp only [Fingerprint.polynomial,map_sum,map_prod,MvPolynomial.eval_X,←Finset.prod_pow_eq_pow_sum,exponent]
  rfl

theorem root_coordinate (H:Model E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) {p:ℕ} (pos:0<p) (j:ℕ) :
    coordinate (rootVector H p) j=∑A∈W,if j=exponent p A then 1 else 0 := by
  rw [root_vector H W odd no,coordinate_sum]
  exact Finset.sum_congr rfl fun A _ => coordinate_power (exponent_lt pos A) j

theorem root_bucket (H:Model E S w) (W:Finset (Finset (Fin w)))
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

def observed {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S]
    (H : Model E S w) (p : ℕ) :=
  (Finset.range p).filter (fun r=>fold (rootVector H p) p r≠0)

theorem observed_eq {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S]
    (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p : ℕ} (pos : 0<p) : observed H p=oddSet W p := by
  simp only [observed,oddSet,root_bucket H W odd no pos]

end Paper7.NormalBarrier.OwnedIsolation
#print axioms Paper7.NormalBarrier.OwnedIsolation.root_coordinate
#print axioms Paper7.NormalBarrier.OwnedIsolation.observed_eq
