import Paper7.NativeBarrierRootTableFile
import Paper7.NativeDfsOriginTableOrder

/-! The actual all-slot scan, after its real empty replies are
removed, is precisely the original retained-point order and every
point's full derivative order. No nominal precision is changed. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin.Table
open NativeMesh NativeBudget NativeDfsSchedule.Point.Menu

attribute [local irreducible] Root.M Root.C NativeDfsLagrange.Original.n0

theorem flatMap_retained {A B:Type*} (xs:List A) (f:A→Bool) (g:A→List B)
    (empty_:∀a,f a=false→g a=[]):xs.flatMap g=(xs.filter f).flatMap g:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    cases h:f a
    · simp only [List.flatMap_cons,List.filter_cons,h,Bool.false_eq_true,↓reduceIte,empty_ a h,List.nil_append,ih]
    · simp only [List.flatMap_cons,List.filter_cons,h,↓reduceIte,ih]

def Problem.point (r:Problem) (t:Points (r.root.k+1) r.root.u):Point:=⟨r.root,t,r.room⟩
def Problem.values (r:Problem):Values r.root.parent:=fun i=>(r.point i.1).coords i.2.val

theorem Problem.original_order (r:Problem):r.entries=ordered r.root.parent r.values:=by
  classical
  let f:Fin r.slots→Bool:=keep (r.root.k+1) r.root.u
  let entries:Fin r.slots→List (Entry r.root.parent):=fun j=>Query.entries ⟨r,j⟩
  have discard (j:Fin r.slots) (h:f j=false):entries j=[]:=by
    change (if h':Query.mark ⟨r,j⟩=true then _ else [])=[]
    have no:Query.mark ⟨r,j⟩≠true:=by change f j≠true;rw [h];decide
    rw [dif_neg no]
  have filtered:(List.finRange r.slots).flatMap entries=(listed (r.root.k+1) r.root.u).flatMap entries:=by
    change (List.finRange r.slots).flatMap entries=((List.finRange r.slots).filter f).flatMap entries
    exact @flatMap_retained (Fin r.slots) (Entry r.root.parent) (List.finRange r.slots) f entries discard
  change (List.ofFn entries).flatten=_
  rw [List.ofFn_eq_map,←List.flatMap_def,filtered]
  rw [←List.finRange_map_get (listed (r.root.k+1) r.root.u),List.flatMap_map]
  unfold ordered
  rw [List.ofFn_eq_map,←List.flatMap_def]
  apply List.flatMap_congr
  intro i _
  let j:Fin r.slots:=(listed (r.root.k+1) r.root.u).get i
  have keep_: Query.mark ⟨r,j⟩=true:=
    (NativePhysicalSlots.member _ j).mp (List.get_mem ..)
  change Query.entries ⟨r,j⟩=_
  rw [Query.entries,dif_pos keep_]
  change (List.ofFn _)=List.ofFn _
  congr 1

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Problem.original_order
