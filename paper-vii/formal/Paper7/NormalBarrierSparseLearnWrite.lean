import Paper7.NormalBarrierSparseResidualSemantics
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsComparedFields

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open LowWeight
open SparseRecognition (Support)
open NativeBinary NativeDfsControl.Parts NativeDfsControl.Files NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation NativePhysicalSlots.File

def changeSet (A:Support w) (j:ℕ) (b:Bool):Support w:=Finset.univ.filter (fun i=>if i.val=j then b=true else i∈A)
theorem set_bit (A:Support w) (j:ℕ) (b:Bool) (i:Fin w):indicator (changeSet A j b) i=if i.val=j then b else indicator A i:=by
  by_cases h:i.val=j <;>simp [changeSet,indicator,h]
theorem sets_true (A:Support w) (i:Fin w):changeSet A i.val true=insert i A:=by
  ext j;by_cases eq:j=i
  · subst j;simp [changeSet]
  · simp [changeSet,Fin.val_ne_of_ne eq,eq]
theorem sets_false (A:Support w) (i:Fin w):changeSet A i.val false=A.erase i:=by
  ext j;by_cases eq:j=i
  · subst j;simp [changeSet]
  · simp [changeSet,Fin.val_ne_of_ne eq,eq]

structure Edit where
  w:ℕ
  A:Support w
  j:ℕ
def editWord (e:Edit):Word:=pair (tally e.j) (asList e.A)
def editCell (a i:Term k) (b:Bool):Rel (k+1):=
  let equal:Rel (k+1):=.pure_ (.eq index i.up)
  .or (.and equal (fixed b)) (.and (.not equal) (.read (a.up.plus index)))
def writePlan (b:Bool):Plan 1:=tagged source (times (second source).size (put (editCell (second source).start (first source).size b)))

theorem write_file (b:Bool):Prints editWord (fun e=>asList (changeSet e.A e.j b)):=by
  classical
  apply primitive _ _ (writePlan b);intro e
  let xs:=editWord e;let n:=xs.length;let v:=fun _:Fin 1=>n;let m:=memory xs
  let p:=times (second source).size (put (editCell (second source).start (first source).size b))
  let u:=extend v (tally e.j).length;let old:=(second source).start;let j:=(first source).size;let C:=n+1
  obtain ⟨out,dim_,word⟩:=pair_within (original xs) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  have number_:j.eval u=e.j:=dim_.length_.trans (List.length_replicate ..)
  have wid:(second source).size.eval u=e.w:=word.length_.trans List.length_ofFn
  have capacity:old.eval u+e.w≤n:=by have h:=word.room;change _+(asList e.A).length≤n at h;simpa only [asList,List.length_ofFn] using h
  have valid:view m (old.eval u) e.w=asList e.A:=by simpa only [asList,List.length_ofFn] using word.view_
  have value_:=view_field m (old.eval u) e.w (indicator e.A) valid
  have cell (t:Fin e.w):((editCell old j b).holds (extend u t.val) m C) ↔ indicator (changeSet e.A e.j b) t=true:=by
    simp only [editCell,Rel.holds,Test.holds,index_value,Term.lifted,number_,fixed_,Term.plus,Term.eval,Bin.eval]
    rw [value_,set_bit];have safe:old.eval u+t.val<C:=by have h:=t.isLt;dsimp [C];omega
    by_cases eq:t.val=e.j <;>simp [eq,safe]
  apply out.trans
  rw [show p=times (second source).size (put (editCell old j b)) from rfl,repeat_ _ _ _ _ _ _ (by rw [wid];omega),wid]
  let ff:=fun i=>if h:i<e.w then indicator (changeSet e.A e.j b) ⟨i,h⟩ else false
  have whole:asList (changeSet e.A e.j b)=(List.range e.w).flatMap (fun i=>[ff i]):=by
    rw [flatten_range,asList];apply congrArg List.ofFn;funext i;simp [ff,i.isLt]
  rw [whole]
  apply List.flatMap_congr;intro i hi
  have fit:=List.mem_range.mp hi
  dsimp only [ff];rw [one_,dif_pos fit];apply congrArg (·::[]);exact Bool.eq_iff_iff.mpr (decide_eq_true_eq.to_iff.trans (cell ⟨i,fit⟩))

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.write_file

