import Paper7.NormalBarrierSparseWalshCIEstimate

/-! A bin with dominant mass returns its original frequency and incurs
at most twice its remaining mass. On every bin the total decoding
error is bounded by eight times its remaining mass plus the ignored
bin value when that bin was outside the retained list. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset Collisions
open scoped BigOperators Classical
variable {D B : Type*}

theorem present (h : D→X w→B) (S : Finset (X w)) (x : X w→ℤ) (p : D×B)
    (positive : 0<main h S x p) : ∃v∈S,h p.1 v=p.2 ∧ |x v|=main h S x p := by
  let f:=fun i=>(x i).natAbs
  change 0<(peak h S f p:ℤ) at positive
  have pos : 0<peak h S f p := by exact_mod_cast positive
  have lt:peak h S f p-1<peak h S f p:=by omega
  obtain ⟨i,hi,hit⟩:=Finset.lt_sup_iff.mp lt
  by_cases e:h p.1 i=p.2
  · rw [if_pos e] at hit
    have bound:=Finset.le_sup (f:=fun i=>if h p.1 i=p.2 then f i else 0) hi
    change (if h p.1 i=p.2 then f i else 0)≤peak h S f p at bound
    rw [if_pos e] at bound
    have equal : f i=peak h S f p:=by omega
    exact ⟨i,hi,e,(Int.natCast_natAbs (x i)).symm.trans (congrArg Int.ofNat equal)⟩
  · rw [if_neg e] at hit;omega

theorem bin_error (h : D→X w→B) (S : Finset (X w)) (x : X w→ℤ) (p : D×B) (T : Finset B) :
    localMass (h p.1) (fun i=>x i-estimate (h p.1) T x i) p.2≤
      8*noise h S x p+(if p.2∈T then 0 else |sketch h x p|) := by
  let M:=main h S x p
  let N:=noise h S x p
  let F_:=localMass (h p.1) x p.2
  let Y:=sketch h x p
  have total : F_=N+M := by unfold N M F_ noise;omega
  have peak_le : 2*M≤|Y|+F_:=peak_bound h S x p
  have y_le : |Y|≤F_:=sum_bound _ _ _
  have noise_nonneg : 0≤N:=by omega
  by_cases keep:p.2∈T
  · rw [if_pos keep,add_zero]
    by_cases big:3*N<M
    · obtain ⟨v,_,vb,sv⟩:=present h S x p (by change 0<M;omega)
      have rest:=rest_mass (h p.1) x v
      rw [vb,sv] at rest
      have off : away (h p.1) x v=N:=by change away (h p.1) x v+M=F_ at rest;omega
      have exact_:=searched (h p.1) x v (by rw [off,sv];exact big)
      have accepted : h p.1 v∈T:=vb ▸ keep
      have loc:=correct_bin (h p.1) T (binsum (h p.1) x) (guess (h p.1) x) x v accepted exact_
      have gp:=local_gap (h p.1) x v
      rw [vb,sv] at gp
      change |Y-x v|≤F_-M at gp
      rw [abs_sub_comm] at gp
      rw [vb,off] at loc
      change localMass (h p.1) (fun i=>x i-estimate (h p.1) T x i) p.2=N+|x v-Y| at loc
      change _≤8*N
      omega
    · have r:=residual_local (h p.1) x (estimate (h p.1) T x) p.2
      have u:=put_bound (h p.1) T (binsum (h p.1) x) (guess (h p.1) x) p.2
      change localMass (h p.1) (estimate (h p.1) T x) p.2≤|Y| at u
      change _≤F_+localMass (h p.1) (estimate (h p.1) T x) p.2 at r
      change _≤8*N
      omega
  · rw [if_neg keep,estimate,outside_mass (h p.1) T (binsum (h p.1) x) (guess (h p.1) x) x p.2 keep]
    change F_≤8*N+|Y|;omega

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.bin_error
