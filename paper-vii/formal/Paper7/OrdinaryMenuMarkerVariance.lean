import Paper7.OrdinaryMenuMarkerLaw
/-! At a fixed shift, a marker can occur in at most two distinct tests,
once at its row and once as the shifted column. Only four terms per row
can have nonzero covariance with that row. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open MainAverage FourCloneMoment FourCloneMoment.LocalLaw
open scoped Classical BigOperators
variable {n:ℕ} {I:Type} [Fintype I]

structure Sheet (I:Type) (n:ℕ) where
  row:I→Row n
  left:Function.Injective (fun i=>(row i).first)
  right:∀{i j z},(row i).second=some z→(row j).second=some z→i=j

theorem card_at_most_one {X:Type} [Fintype X] (p:X→Prop) [DecidablePred p]
    (h:∀i j,p i→p j→i=j):(Finset.univ.filter p).card≤1:=by
  apply Finset.card_le_one.mpr;intro i hi j hj;exact h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

def Sheet.users (d:Sheet I n) (k:Fin n):Finset I:=
  (Finset.univ.filter (fun i=>(d.row i).first=k))∪(Finset.univ.filter (fun i=>(d.row i).second=some k))
theorem Sheet.touch (d:Sheet I n) (j:I) {k:Fin n} (h:k∈(d.row j).support):j∈d.users k:=by
  rcases Finset.mem_insert.mp h with e|e
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using e⟩)
theorem Sheet.users_size (d:Sheet I n) (k:Fin n):(d.users k).card≤2:=by
  have left:=card_at_most_one (fun i=>(d.row i).first=k) (fun i j a b=>d.left (a.trans b.symm))
  have right:=card_at_most_one (fun i=>(d.row i).second=some k) (fun i j a b=>d.right a b)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add left right)
def Sheet.neighbors (d:Sheet I n) (i:I):Finset I:=(d.row i).support.biUnion d.users
theorem Sheet.neighbor_count (d:Sheet I n) (i:I):(d.neighbors i).card≤4:=by
  apply Finset.card_biUnion_le.trans
  calc _≤∑k∈(d.row i).support,2:=Finset.sum_le_sum (fun k _=>d.users_size k)
       _≤4:=by simpa using Nat.mul_le_mul_right 2 (d.row i).support_size

def Sheet.total (d:Sheet I n) (x:Tape n):ℤ:=∑i,(d.row i).center x
theorem Sheet.uncorrelated (d:Sheet I n) (i j:I) (out:j∉d.neighbors i):
    mean (fun x:Tape n=>((d.row i).center x:ℚ)*((d.row j).center x:ℚ))=0:=by
  apply covariance;apply Finset.disjoint_left.mpr;intro k a b
  exact out (Finset.mem_biUnion.mpr ⟨k,a,d.touch j b⟩)

theorem Sheet.variance (d:Sheet I n):mean (fun x:Tape n=>(d.total x:ℚ)^2)≤64*(Fintype.card I:ℚ):=by
  let cov:=fun i j=>mean (fun x:Tape n=>((d.row i).center x:ℚ)*((d.row j).center x:ℚ))
  have expand(x:Tape n):(d.total x:ℚ)^2=∑i,∑j,((d.row i).center x:ℚ)*((d.row j).center x:ℚ):=by
    simp only [total,Int.cast_sum,pow_two,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]
  have local_ (i:I):∑j,cov i j≤64:=by
    have support:∑j,cov i j=∑j∈d.neighbors i,cov i j:=by
      apply (Finset.sum_subset (Finset.subset_univ _) (fun j _ out=>d.uncorrelated i j out)).symm
    rw [support]
    calc _≤∑_j∈d.neighbors i,(16:ℚ):=Finset.sum_le_sum (fun j _=>covariance_cap _ _)
         _≤64:=by simp only [Finset.sum_const,nsmul_eq_mul];have h:=d.neighbor_count i;exact_mod_cast (show (d.neighbors i).card*16≤64 by omega)
  simp_rw [expand,mean_sum];calc
    _≤∑_i:I,(64:ℚ):=Finset.sum_le_sum (fun i _=>local_ i)
    _=_:=by simp [mul_comm]

end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.Sheet.variance
