import Paper7.CircuitOracleCounterPieces

/-! A fixed local scan from any physical source position copies a
maximal matching prefix. The interval proof permits embedded zeros and
explicitly accounts for every visited digit. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Tagged
open Counter

def dataAt (i : ℕ) (w : Word) : Data 0 := ⟨i,Fin.elim0,w⟩
def copy (pass : Bool→Bool) : Code 0 1 := ⟨0,0,fun _ sn =>
  if sn.present && pass sn.value then .move ⟨0,.right,Fin.elim0,some sn.value⟩ else .stop⟩

theorem at_first (l t : Word) (v : Bool) :
    RawWriter.sourceCell (Fields.word (l++v::t)) (l.length:ℤ) 0=v ∧
    RawWriter.sourceCell (Fields.word (l++v::t)) (l.length:ℤ) 1=true := by
  have index : l.length<(l++v::t).length := by simp
  have b := at_cell (Fields.word (l++v::t)) l.length index
  simpa [Fields.word,List.get_eq_getElem,List.getElem_append_right] using b

theorem single (l t w : Word) (v : Bool) (pass : Bool→Bool) (A : Word→Bool) (yes : pass v=true) :
    tick (copy pass) (Fields.word (l++v::t)) A ((dataAt l.length w).atPC 0)=
      (dataAt (l.length+1) (w++[v])).atPC 0 := by
  have h := at_first l t v
  simp [tick,copy,dataAt,snapshot,Data.atPC,h,yes,edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,emit]
  funext j
  exact Fin.elim0 j

theorem interval (l m t w : Word) (pass : Bool→Bool) (A : Word→Bool) (yes : ∀v∈m,pass v=true) :
    steps (copy pass) (Fields.word (l++(m++t))) A ((dataAt l.length w).atPC 0) m.length=
      (dataAt (l.length+m.length) (w++m)).atPC 0 := by
  induction m generalizing l w with
  | nil => simp [steps]
  | cons v m ih =>
    have h := single l (m++t) w v pass A (yes v (by simp))
    have more := ih (l++[v]) (w++[v]) (fun b hb => yes b (by simp [hb]))
    rw [List.length_cons,Nat.add_comm m.length 1,add_steps]
    simp only [steps,List.cons_append]
    rw [h]
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm 1 m.length] using more

theorem end_blank (l w : Word) (pass : Bool→Bool) :
    (copy pass).fetch 0 (snapshot (Fields.word l) ((dataAt l.length w).atPC (0:Fin 1)))=.stop := by
  have h := after_cell (Fields.word l)
  simp [copy,dataAt,snapshot,Data.atPC,Fields.word] at h ⊢
  rw [h]
  simp

theorem end_false (l t w : Word) :
    (copy id).fetch 0 (snapshot (Fields.word (l++false::t)) ((dataAt l.length w).atPC (0:Fin 1)))=.stop := by
  simp [copy,dataAt,snapshot,Data.atPC,at_first]

def skip : Code 0 2 := ⟨0,1,fun pc _ => if pc=0 then .move ⟨1,.right,Fin.elim0,none⟩ else .stop⟩

theorem skipped (x : ReductionLanguages.Input) (A : Word→Bool) (n : ℕ) (w : Word) :
    Runs (.ofCode skip) x A (dataAt n w) (dataAt (n+1) w) 1 := by
  refine ⟨(1:Fin 2),1,le_rfl,?_,rfl⟩
  change tick skip x A ((dataAt n w).atPC 0)=(dataAt (n+1) w).atPC 1
  simp [tick,skip,Data.atPC,dataAt,edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,emit]
  funext j
  exact Fin.elim0 j

end Paper7.CircuitLanguages.Relativized.Counter.Tagged
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Tagged.interval
