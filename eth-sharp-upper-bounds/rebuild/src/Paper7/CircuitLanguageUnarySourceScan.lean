import Paper7.CircuitOracleCountBank
import Paper7.CircuitLanguageCounterChoice

/-! Inspect every actual primary source bit. The length and the initial
root deficit receive the measured input length. A third register counts
zero bits, so every non-unary source obtains a rejected short query. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryScan
open Relativized Counter CountBank

def changes (b : Bool) (i : Fin 13) : Move :=
  if i=11 ∨ i=12 ∨ (i=8 ∧ b=false) then .right else .stay
def code : Code 13 1 := ⟨0,0,fun _ sn=>if sn.present then .move ⟨0,.right,changes sn.value,none⟩ else .stop⟩
def regs (n err : ℕ) (i : Fin 13) := if i=11 ∨ i=12 then n else if i=8 then err else 0
def bad (x : ReductionLanguages.Input) (n : ℕ) := ((sourceWord x).take n).count false
def stage (x : ReductionLanguages.Input) (n : ℕ) : Data 13 := ⟨n,regs n (bad x n),[]⟩

theorem next (x : ReductionLanguages.Input) (A : Word→Bool) (t : ℕ) (live : t<x.1) :
    tick code x A ((stage x t).atPC 0)=(stage x (t+1)).atPC 0 := by
  have inside : t<(sourceWord x).length := by simpa [sourceWord] using live
  have digit : (sourceWord x)[t]=x.2 ⟨t,live⟩ := List.getElem_ofFn ..
  have cell := at_cell x t live
  simp only [tick,code,snapshot,Data.atPC,stage,cell,if_true,edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,
    Nat.cast_add,Nat.cast_one,bad,List.take_succ_eq_append_getElem inside,List.count_append,digit,emit]
  simp +decide
  funext i
  fin_cases i <;> cases bit : x.2 ⟨t,live⟩ <;> simp +decide [changes,regs,Move.nat]

theorem counted (x : ReductionLanguages.Input) (A : Word→Bool) :
    Runs (.ofCode code) x A Data.empty (stage x x.1) x.1 := by
  have path (t : ℕ) (fit : t≤x.1) : steps code x A (Data.empty.atPC 0) t=(stage x t).atPC 0 := by
    induction t with
    | zero=>
      simp [stage,bad,Data.empty,Data.atPC,steps]
      funext j;by_cases h : j=11 ∨ j=12 <;> simp [regs,h]
    | succ t ih=>rw [steps,ih (by omega),next x A t (by omega)]
  refine ⟨(0:Fin 1),x.1,le_rfl,path _ le_rfl,?_⟩
  change code.fetch 0 _=.stop
  simp [code,snapshot,stage,Data.atPC,after_cell]

theorem unary (w : Word) : w.count false=0 ↔ w=List.replicate w.length true := by
  induction w with
  | nil=>simp
  | cons b w ih=>cases b <;> simp [List.replicate_succ,ih]

abbrev clean (x : ReductionLanguages.Input) := (Fields.bits x).count false=0

theorem length (x : ReductionLanguages.Input) (ok : clean x) :
    (stage x x.1).regs=(bank x.1 0 x.1 (empty [])).reg := by
  have eq : bad x x.1=0 := by
    have len : (sourceWord x).length=x.1 := by simp [sourceWord]
    simpa only [bad,←len,List.take_length] using ok
  funext i
  fin_cases i <;> simp +decide [stage,regs,eq,bank,WordSimulation.MultiTape.CounterCode.Stmt.Placement.fill,
    layout,outer,WordSimulation.MultiTape.Placement.Layout.prefix,empty]

theorem marked (x : ReductionLanguages.Input) :
    Control.guardAt (fun z : Snap 13=>z.zero 8) x (stage x x.1)=decide (clean x) := by
  have le : (sourceWord x).length≤x.1 := by simp [sourceWord]
  change decide (bad x x.1=0)=decide ((Fields.bits x).count false=0)
  simp only [bad,List.take_of_length_le le]
  rfl

end Paper7.CircuitLanguages.Preparation.UnaryScan
#print axioms Paper7.CircuitLanguages.Preparation.UnaryScan.counted
#print axioms Paper7.CircuitLanguages.Preparation.UnaryScan.marked
