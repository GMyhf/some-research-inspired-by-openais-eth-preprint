import Paper7.DegreeThreePlaneOrder

/-! The physical variable bank is in chronological insertion order.
Each of its positions has exactly one original clause/literal address,
and the opposite bank is indexed by that address. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
open PlaneCross
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)

abbrev Q:=3*m
def label (i:Fin (3*m)):Occurrence.Label n m:=(Occurrence.route T).reverse[i.val]'(by
  rw [List.length_reverse,Occurrence.length_];exact i.isLt)

theorem member (i:Fin (3*m)):label T i∈T.pairs:=by
  apply (Occurrence.perm T).mem_iff.mp
  apply List.mem_reverse.mp
  exact List.getElem_mem _

private theorem represented (i:Fin (3*m)):∃j:Fin (m*3),label T i=Occurrence.item T j:=by
  obtain ⟨j,e⟩:=List.mem_ofFn.mp (member T i)
  exact ⟨j,e.symm⟩

def dest (i:Fin (3*m)):Fin (3*m):=⟨Occurrence.address (label T i),by
  obtain ⟨j,eq⟩:=represented T i
  rw [eq,Occurrence.item_address];have:=j.isLt;omega⟩

def occurrence (i:Fin (3*m)):Fin m×Fin 3:=finProdFinEquiv.symm ((dest T i).cast (Nat.mul_comm ..))
def owner (i:Fin (3*m)):Fin n:=T.owner (occurrence T i).1 (occurrence T i).2

theorem actual (i:Fin (3*m)):label T i=T.pair_ (occurrence T i).1 (occurrence T i).2:=by
  obtain ⟨j,e⟩:=represented T i
  have eq:((dest T i).cast (Nat.mul_comm ..))=j:=by
    apply Fin.ext;change Occurrence.address (label T i)=j.val
    rw [e,Occurrence.item_address]
  unfold occurrence;rw [eq];exact e

theorem dest_injective:Function.Injective (dest T):=by
  intro i j same
  have li:=actual T i;have lj:=actual T j
  have ep:occurrence T i=occurrence T j:=by unfold occurrence;rw [same]
  rw [ep,←lj] at li
  have unique_:((Occurrence.route T).reverse).Nodup:=by
    apply List.nodup_reverse.mpr
    exact List.Nodup.of_map _ (Occurrence.distinct_targets T)
  let k:Fin (Occurrence.route T).reverse.length:=⟨i.val,by rw [List.length_reverse,Occurrence.length_];exact i.isLt⟩
  let l:Fin (Occurrence.route T).reverse.length:=⟨j.val,by rw [List.length_reverse,Occurrence.length_];exact j.isLt⟩
  have hm:=List.nodup_iff_injective_getElem.mp unique_
  have measured:=congrArg (Fin.val : Fin (Occurrence.route T).reverse.length→ℕ) (@hm k l li)
  exact Fin.ext measured

def addresses:Fin (3*m)≃Fin (3*m):=Equiv.ofBijective (dest T) ⟨dest_injective T,Finite.surjective_of_injective (dest_injective T)⟩

theorem owner_order {i j:Fin (3*m)} (h:i<j):(owner T i).val≤(owner T j).val:=by
  have hi:=i.isLt;have hj:=j.isLt
  have hr:(Occurrence.route T).reverse.length=3*m:=by rw [List.length_reverse,Occurrence.length_]
  have k:=List.pairwise_iff_getElem.mp (Occurrence.source_order T) i.val j.val (hr.symm ▸ hi) (hr.symm ▸ hj) h
  change Occurrence.origin (label T i)≤Occurrence.origin (label T j) at k
  have orig (a:Fin (3*m)):Occurrence.origin (label T a)=m*3*(owner T a).val+(dest T a).val:=by
    change Occurrence.origin (label T a)=_+Occurrence.address (label T a)
    rw [actual];rfl
  rw [orig,orig] at k
  by_contra h'
  have bigger:(owner T j).val+1≤(owner T i).val:=by omega
  have z:=Nat.mul_le_mul_left (m*3) bigger
  rw [Nat.mul_add_one] at z
  have dj: (dest T j).val<m*3:=by have:=(dest T j).isLt;omega
  omega

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.addresses
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.owner_order
