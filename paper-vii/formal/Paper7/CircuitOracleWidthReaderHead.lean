import Paper7.CircuitOracleWidthMachine
import Paper7.CircuitLanguageCounterChoice

/-! Read the self-delimiting prefix of the computed width on the
actual paired tape, retaining the number of following digit cells.
The row is still present unchanged after that field. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.WidthReader
open Preparation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def regs (v h : ℕ) (i : Fin 13) := if i=10 then v else if i=12 then h else 0
def data (z v h : ℕ) : Data 13 := ⟨z,regs v h,[]⟩
def readHead : Code 13 2 := ⟨0,1,fun pc s=>if pc=0 then
  if s.value then .move ⟨0,.right,fun i=>if i=12 then .right else .stay,none⟩
  else .move ⟨1,.right,fun _=>.stay,none⟩ else .stop⟩

theorem head_one (l t : Word) (A : Word→Bool) (j : ℕ) :
    tick readHead (Fields.word (l++true::t)) A ((data l.length 0 j).atPC 0)=
      (data (l.length+1) 0 (j+1)).atPC 0 := by
  simp [tick,readHead,snapshot,Data.atPC,data,Tagged.at_first,edit,Move.int,Move.code,displacement,emit]
  funext i;fin_cases i <;> simp +decide [regs,Move.nat]

theorem head_end (l t : Word) (A : Word→Bool) (j : ℕ) :
    tick readHead (Fields.word (l++false::t)) A ((data l.length 0 j).atPC 0)=
      (data (l.length+1) 0 j).atPC 1 := by
  simp [tick,readHead,snapshot,Data.atPC,data,Tagged.at_first,edit,Move.int,Move.code,Move.nat,displacement,emit]

theorem header (l y : Word) (A : Word→Bool) (h j : ℕ) :
    steps readHead (Fields.word (l++(List.replicate h true++(false::y)))) A ((data l.length 0 j).atPC 0) (h+1)=
      (data (l.length+h+1) 0 (j+h)).atPC 1 := by
  induction h generalizing l j with
  | zero=>simpa [steps] using head_end l y A j
  | succ h ih=>
    let tail:=List.replicate h true++(false::y)
    rw [List.replicate_succ,List.cons_append,show h+1+1=1+(h+1) by omega,add_steps]
    simp only [steps,head_one]
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,tail,
      Nat.add_assoc,Nat.add_comm 1 h] using ih (l++[true]) (j+1)

theorem opened (v x : Word) (A : Word→Bool) :
    Runs (.ofCode readHead) (Fields.word (Tagged.pairWord v x)) A Data.empty (data (v.length+1) 0 v.length) (v.length+1) := by
  have init : data 0 0 0=Data.empty := by
    unfold data Data.empty
    congr 1
    funext j;simp [regs]
  refine ⟨(1:Fin 2),v.length+1,le_rfl,?_,rfl⟩
  have H:=header [] (v++x) A v.length 0
  simpa [Tagged.pairWord,Fields.unary,List.append_assoc,init] using H

end Paper7.CircuitLanguages.Relativized.Counter.WidthReader
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthReader.opened
