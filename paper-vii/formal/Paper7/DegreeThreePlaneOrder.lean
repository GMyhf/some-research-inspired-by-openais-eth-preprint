import Paper7.DegreeThreePlaneOccurrence
import Paper7.DegreeThreePlaneSweep
import Paper7.DegreeThreeCompilerRequests

/-! The source's two bank ranks are actual permutations of distinct
occurrence addresses, even when two or three slots have the same owner. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence
open scoped Classical
variable {n m:ℕ}
def item (T:ExactTable n m) (i:Fin (m*3)):Label n m:=
  T.pair_ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
theorem item_address (T:ExactTable n m) (i:Fin (m*3)):address (item T i)=i.val:=by
  let x:=finProdFinEquiv.symm i
  have h:x.2.val+3*x.1.val=i.val:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change 3*x.1.val+x.2.val=i.val;omega
theorem item_target (T:ExactTable n m) (i:Fin (m*3)):target (item T i)=m*3-(i.val+1):=by
  rw [target,item_address]
theorem item_origin (T:ExactTable n m) (i:Fin (m*3)):origin (item T i)=m*3*(T.owner (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).val+i.val:=by
  change m*3*_+address (item T i)=_;rw [item_address]
theorem distinct_targets (T:ExactTable n m):((route T).map target).Nodup:=by
  apply ((perm T).map target).nodup_iff.mpr
  change ((List.ofFn (item T)).map target).Nodup
  rw [List.map_ofFn,List.nodup_ofFn]
  intro a b h;change target (item T a)=target (item T b) at h
  rw [item_target,item_target] at h
  apply Fin.ext;have ha:=a.isLt;have hb:=b.isLt;omega

theorem ranks {old:List (Label n m)} {T:ExactTable n m} (suffix:old <:+ route T):
    Function.Injective (fun j:Fin old.length=>target old[j.val]):=by
  obtain ⟨ys,eq⟩:=suffix
  have h:=distinct_targets T;rw [←eq,List.map_append] at h
  have no: (old.map target).Nodup:=List.Nodup.of_append_right h
  intro a b same
  let a':Fin (old.map target).length:=⟨a.val,by simpa only [List.length_map] using a.isLt⟩
  let b':Fin (old.map target).length:=⟨b.val,by simpa only [List.length_map] using b.isLt⟩
  have hit:(old.map target)[a'.val]=(old.map target)[b'.val]:=by simpa only [a',b',List.getElem_map] using same
  have inj:=List.nodup_iff_injective_getElem.mp no
  have eq:a'=b':=@inj a' b' hit
  have value:=congrArg (Fin.val : Fin (old.map target).length→ℕ) eq
  exact Fin.ext value

theorem sweep (T:ExactTable n m) (p:Label n m) (old:List (Label n m)) (suffix:old <:+ route T)
    (outside:List (Option (Fin old.length))):
    let key:=fun j:Fin old.length=>target old[j.val]
    let before:=Sweep.lows key (target p) (Sweep.bank target old)
    let after:=Sweep.highs key (target p) (Sweep.bank target old)
    Sweep.Moves ((Sweep.bank target old).map some++none::outside) (Schedule.crossings target p old)
      (before.map some++none::(after.map some++outside)):=
  Sweep.inserted target p old (ranks suffix) outside
end Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence.sweep
