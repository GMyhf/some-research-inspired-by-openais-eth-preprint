import Paper7.NormalBarrierSparseWalshCIRetain
import Paper7.NormalBarrierSparseWalshCIThreshold

/-! For every sparse current state the public candidate family contains
an update with small residual error. Neither the distinguished seed nor
the proof comparator is used by the decoder. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset Condenser QuadraticVerifier
open scoped BigOperators Classical
local instance (priority := 10000) updateWordsEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _
variable {D B : Type*} [Fintype D] [Fintype B] [Nonempty D]

def proposal (h : D→X w→B) (k : ℕ) (addresses : List B) (x y : X w→ℤ) (t : D) :=
  let r:= fun i=>x i-y i
  fun i=>y i+estimate (h t) (retained (h t) r addresses (2*k)) r i

theorem good_update (h : D→X w→B) (k loss : ℕ) (ld : loss≤Fintype.card D)
    (expands : ∀S:Finset (X w),S.card≤4*k →
      (Fintype.card D-loss)*S.card≤(visited h S).card)
    (addresses : List B) (unique : addresses.Nodup) (full : addresses.toFinset=univ)
    (x y : X w→ℤ) (yc : (support y).card≤k) (U : Finset (X w)) (uc : U.card≤k) :
    ∃t:D,(Fintype.card D:ℤ)*dist x (proposal h k addresses x y t)≤
      8*(loss:ℤ)*dist x y + 9*(Fintype.card D:ℤ)*part Uᶜ x := by
  let S:=U∪support y
  let r:=fun i=>x i-y i
  let d:ℤ:=Fintype.card D
  let l:ℤ:=loss
  have cap : S.card≤2*k:=(card_union_le _ _).trans (by omega)
  have small : part Sᶜ r≤part Uᶜ x := by
    rw [outside x y S subset_union_right]
    exact part_mono (compl_subset_compl.mpr subset_union_left) x
  have split_ := partition r S
  obtain ⟨t,seed⟩:=good_seed h (4*k) (Fintype.card D-loss) expands S (by omega) r
  rw [Nat.cast_sub ld] at seed
  change d*(∑b,noise h S r (t,b))≤d*l1 r-(d-l)*part S r at seed
  have le_l : 0≤l:=by positivity
  have le_d : 0≤d:=by positivity
  have rem:=mul_le_mul_of_nonneg_left small le_d
  have core:=mul_le_mul_of_nonneg_left (part_le S r) le_l
  have scaled_partition := congrArg (fun z=>d*z) split_
  change d*(part S r+part Sᶜ r)=d*l1 r at scaled_partition
  have collision : d*(∑b,noise h S r (t,b))≤l*l1 r+d*part Uᶜ x := by
    nlinarith only [seed,scaled_partition,rem,core]
  let Δ:=estimate (h t) (retained (h t) r addresses (2*k)) r
  have err := one_seed h S r addresses unique full (2*k) cap t
  have weighted := mul_le_mul_of_nonneg_left err le_d
  change d*l1 (fun i=>r i-Δ i)≤d*(8*(∑b,noise h S r (t,b))+part Sᶜ r) at weighted
  have equiv : dist x (proposal h k addresses x y t)=l1 (fun i=>r i-Δ i) := by
    unfold dist;congr 1;funext i;change x i-(y i+Δ i)=(x i-y i)-Δ i;omega
  refine ⟨t,?_⟩;rw [equiv]
  change d*l1 (fun i=>r i-Δ i)≤8*l*l1 r+9*d*part Uᶜ x
  nlinarith only [weighted,collision,rem]

omit [Fintype B] [Fintype D] [Nonempty D] in
theorem proposal_size (h : D→X w→B) (k : ℕ) (addresses : List B) (unique : addresses.Nodup)
    (x y : X w→ℤ) (yc : (support y).card≤k) (t : D) : (support (proposal h k addresses x y t)).card≤3*k := by
  let r:=fun i=>x i-y i
  let T:=retained (h t) r addresses (2*k)
  let Δ:=estimate (h t) T r
  have bound := support_estimate (h t) T (binsum (h t) r) (guess (h t) r)
  change (support Δ).card≤T.card at bound
  have size:T.card≤2*k := (Largest.size _ _ _ unique).le.trans (min_le_left ..)
  exact ((card_le_card (support_sum y Δ)).trans (card_union_le ..)).trans (by omega)

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.good_update
