import Paper7.CircuitLanguageUnaryFields

/-! Copy exactly the prescribed number of witness cells from the
remaining source tape. Beyond its right end, the physical value track
is zero. The loop consumes one transition per emitted output cell. -/
namespace Paper7.CircuitLanguages.Preparation.WitnessSlice
open Relativized Counter WordSimulation.MultiTape

def digits (w : Word) (n : ℕ) : Word := List.ofFn (fun j : Fin n => (w[j.val]?).getD false)

theorem cell (w : Word) (j : ℕ) : RawWriter.sourceCell (Fields.word w) (j:ℤ) 0=(w[j]?).getD false := by
  by_cases h : j<w.length
  · simp [RawWriter.sourceCell,Fields.word,h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp [RawWriter.sourceCell,Fields.word,h]

theorem at_position (l w : Word) (j : ℕ) :
    RawWriter.sourceCell (Fields.word (l++w)) ((l.length+j:ℕ):ℤ) 0=(w[j]?).getD false := by
  rw [cell,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem succ (w : Word) (n : ℕ) : digits w (n+1)=digits w n++[(w[n]?).getD false] := by
  rw [digits,List.ofFn_succ',List.concat_eq_append]
  rfl

theorem before (w z : Word) : digits (w++z) w.length=w := by
  apply List.ext_getElem
  · simp [digits]
  · intro i h h'
    simp [digits,List.getElem?_append_left h',List.getElem?_eq_getElem h']

def code : Code 10 1 := ⟨0,0,fun _ sn => if sn.zero 1 then .stop else
  .move ⟨0,.right,fun i => if i=1 then .left else .stay,some sn.value⟩⟩

def fill (l w out : Word) (r : Fin 10→ℕ) (i : ℕ) : Data 10 :=
  ⟨l.length+i,fun j=>if j=1 then r 1-i else r j,out++digits w i⟩

theorem next (l w out : Word) (r : Fin 10→ℕ) (i : ℕ) (live : i<r 1) (A : Word→Bool) :
    tick code (Fields.word (l++w)) A ((fill l w out r i).atPC 0)=(fill l w out r (i+1)).atPC 0 := by
  have nz : r 1-i≠0 := by omega
  have val := at_position l w i
  rw [Nat.cast_add] at val
  simp [tick,code,snapshot,Data.atPC,fill,nz,edit,Move.int,Move.code,displacement,emit,succ,val,Int.add_assoc]
  funext j
  by_cases eq : j=1 <;> simp [eq,Move.nat,Nat.sub_sub]

theorem copied (l w out : Word) (r : Fin 10→ℕ) (A : Word→Bool) :
    Runs (.ofCode code) (Fields.word (l++w)) A ⟨l.length,r,out⟩ (fill l w out r (r 1)) (r 1) := by
  have steps_ (i : ℕ) (small : i≤r 1) : steps code (Fields.word (l++w)) A ((⟨l.length,r,out⟩:Data 10).atPC 0) i=
      (fill l w out r i).atPC 0 := by
    induction i with
    | zero =>
      simp [steps,fill,Data.atPC,digits]
      funext j
      by_cases eq : j=1 <;> simp [eq]
    | succ i ih => rw [steps,ih (by omega),next _ _ _ _ _ (by omega)]
  refine ⟨(0:Fin 1),r 1,le_rfl,steps_ _ le_rfl,?_⟩
  change code.fetch 0 _=.stop
  simp [code,fill,Data.atPC,snapshot]

end Paper7.CircuitLanguages.Preparation.WitnessSlice
#print axioms Paper7.CircuitLanguages.Preparation.WitnessSlice.copied
