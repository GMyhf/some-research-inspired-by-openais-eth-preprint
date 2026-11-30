import Paper7.NormalBarrierSparseWalshCILargest
import Paper7.NormalBarrierSparseWalshCIBinError

/-! Actual bin selection by sorting the list of bin addresses. The
unselected signed measurements have total absolute value at most
the mass outside any source set captured within the bin budget. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset
open scoped BigOperators Classical
local instance (priority := 10000) {n : ℕ} : DecidableEq (QuadraticVerifier.X n) := Classical.decEq _
variable {I B : Type*} [Fintype I] [Fintype B]

def retained (h : I→B) (x : I→ℤ) (addresses : List B) (k : ℕ) : Finset B :=
  Largest.top (fun b=>(binsum h x b).natAbs) addresses k

theorem optimal_part {J : Type*} (x : J→ℤ) (addresses : List J) (unique : addresses.Nodup)
    (k : ℕ) (U : Finset J) (within : U⊆addresses.toFinset) (cap : U.card≤k) :
    part U x≤part (Largest.top (fun i=>(x i).natAbs) addresses k) x := by
  have h:=Largest.optimal (fun i=>(x i).natAbs) addresses unique k U within cap
  have c:((∑i∈U,(x i).natAbs:ℕ):ℤ)≤(∑i∈Largest.top (fun i=>(x i).natAbs) addresses k,(x i).natAbs:ℕ) := by exact_mod_cast h
  simpa only [part,Nat.cast_sum,Int.natCast_natAbs] using c

omit [Fintype B] in
theorem invisible (h : I→B) (S : Finset I) (x : I→ℤ) (b : B) (off : b∉S.image h) :
    binsum h x b=binsum h (fun i=>if i∈S then 0 else x i) b := by
  apply sum_congr rfl;intro i _
  by_cases mem:i∈S
  · have ne : h i≠b := fun e=>off (mem_image.mpr ⟨i,mem,e⟩)
    simp [ne]
  · simp [mem]

theorem restrict_norm (S : Finset I) (x : I→ℤ) :
    l1 (fun i=>if i∈S then 0 else x i)=part Sᶜ x := by
  unfold l1 part
  have eq : Sᶜ=univ.filter (fun i=>i∉S) := by ext;simp
  rw [eq,sum_filter]
  apply sum_congr rfl;intro i _;by_cases e:i∈S <;> simp [e]

theorem omitted (h : I→B) (S : Finset I) (x : I→ℤ) (addresses : List B)
    (unique : addresses.Nodup) (full : addresses.toFinset=univ) (k : ℕ) (cap : S.card≤k) :
    part (retained h x addresses k)ᶜ (binsum h x)≤part Sᶜ x := by
  let Y:=binsum h x
  let U:=S.image h
  let T:=retained h x addresses k
  have comparison : part U Y≤part T Y :=
    optimal_part Y addresses unique k U (by rw [full];exact subset_univ _) (card_image_le.trans cap)
  have a:=partition Y U
  have t:=partition Y T
  have away : part Tᶜ Y≤part Uᶜ Y:=by omega
  let r:=fun i=>if i∈S then 0 else x i
  calc
    _ ≤ part Uᶜ Y := away
    _ ≤ ∑b∈Uᶜ,localMass h r b := by
      apply sum_le_sum;intro b hb
      have out_ : b∉S.image h:=mem_compl.mp hb
      change |binsum h x b|≤_
      rw [invisible h S x b out_]
      exact sum_bound h r b
    _ ≤ ∑b,localMass h r b := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _=>local_nonneg h r b)
    _ = _ := (all_mass h r).trans (restrict_norm S x)

set_option maxHeartbeats 800000 in
theorem one_seed {D : Type*} (h : D→QuadraticVerifier.X w→B)
    (S : Finset (QuadraticVerifier.X w)) (x : QuadraticVerifier.X w→ℤ)
    (addresses : List B) (unique : addresses.Nodup) (full : addresses.toFinset=univ)
    (k : ℕ) (cap:S.card≤k) (t : D) :
    l1 (fun i=>x i-estimate (h t) (retained (h t) x addresses k) x i) ≤
      8*(∑b,noise h S x (t,b))+part Sᶜ x := by
  let T:=retained (h t) x addresses k
  have pt:=sum_le_sum (s:=univ) (fun b _=>bin_error h S x (t,b) T)
  change (∑b:B,localMass (h t) (fun i=>x i-estimate (h t) T x i) b)≤
    ∑b:B,(8*noise h S x (t,b)+(if b∈T then 0 else |sketch h x (t,b)|)) at pt
  rw [all_mass,sum_add_distrib,←Finset.mul_sum] at pt
  have selected : (∑b,if b∈T then (0:ℤ) else |sketch h x (t,b)|)=part Tᶜ (binsum (h t) x) := by
    rw [←restrict_norm T (binsum (h t) x)]
    unfold l1
    apply sum_congr rfl;intro b _
    by_cases e:b∈T <;> simp [e,sketch]
  rw [selected] at pt
  apply pt.trans
  apply add_le_add_left
  exact omitted (h t) S x addresses unique full k cap

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.one_seed
