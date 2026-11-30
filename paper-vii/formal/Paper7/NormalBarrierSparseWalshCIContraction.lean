import Paper7.NormalBarrierSparseWalshCIGoodUpdate
import Paper7.NormalBarrierSparseWalshCICompare
import Paper7.NormalBarrierSparseWalshCIPrune

/-! A whole decodable update contracts the residual. The winning seed is
the public minimum over the signed residual sketches; no seed is
chosen using the true approximation error. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset Condenser
open scoped BigOperators Classical
local instance (priority := 10000) contractionWordsEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _
variable {D B : Type*} [Fintype D] [Fintype B] [Nonempty D]

def proposedScore (h : D→X w→B) (k : ℕ) (addresses : List B) (x y : X w→ℤ) (t : D) :=
  l1 (sketch h (fun i=>x i-proposal h k addresses x y t i))

theorem contraction (h : D→X w→B) (k loss : ℕ) (ld : 128*loss≤Fintype.card D)
    (expands : ∀S:Finset (X w),S.card≤4*k →
      (Fintype.card D-loss)*S.card≤(visited h S).card)
    (addresses : List B) (unique : addresses.Nodup) (full : addresses.toFinset=univ)
    (x y : X w→ℤ) (yc : (support y).card≤k) (U : Finset (X w)) (uc : U.card≤k)
    (t : D) (smallest : ∀a,proposedScore h k addresses x y t≤proposedScore h k addresses x y a)
    (keys : List (X w)) (uniq : keys.Nodup) (repr_ : support (proposal h k addresses x y t)⊆keys.toFinset) :
    2*dist x (pruned k keys (proposal h k addresses x y t))≤dist x y+90*part Uᶜ x := by
  let d:ℤ:=Fintype.card D
  let l:ℤ:=loss
  let E:=part Uᶜ x
  let P:=proposal h k addresses x y
  obtain ⟨g,good⟩:=good_update h k loss (by omega) expands addresses unique full x y yc U uc
  change d*dist x (P g)≤8*l*dist x y+9*d*E at good
  have best:=smallest g
  have upp:=upper h (fun i=>x i-P g i)
  change proposedScore h k addresses x y g≤d*dist x (P g) at upp
  have low:=compare h k loss (by omega) expands x (P t) (proposal_size h k addresses unique x y yc t) U uc
  change d*dist x (P t)≤2*proposedScore h k addresses x y t+4*d*E at low
  have pos:0<d:=by dsimp [d];exact_mod_cast Fintype.card_pos (α:=D)
  have el:64*l≤d:=by dsimp [l,d];exact_mod_cast (show 64*loss≤Fintype.card D by omega)
  have prod:=mul_le_mul_of_nonneg_right el (part_nonneg univ (fun i=>x i-y i))
  change 64*l*dist x y≤d*dist x y at prod
  have prune:=mul_le_mul_of_nonneg_left (prune_error k keys uniq x (P t) repr_ U uc) pos.le
  change d*dist x (pruned k keys (P t))≤d*(2*dist x (P t)+E) at prune
  apply (mul_le_mul_iff_right₀ pos).mp
  change d*(2*dist x (pruned k keys (P t)))≤d*(dist x y+90*E)
  nlinarith only [good,best,upp,low,prod,prune]

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.contraction
