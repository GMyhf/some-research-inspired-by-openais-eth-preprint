import Paper7.CircuitLanguageExactWidthSharpCountCalls
import Paper7.NativeDfsFileCallback

/-! Count a raw Boolean period bitmap and print its short binary numeral.
The counter head grows by a single cell per true bit, and the existing
linear-logarithmic numeral writer performs the final conversion. -/
namespace Paper7.NormalBarrier.QuotientRecovery.FlagCount
open CircuitLanguages CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape ReductionLanguages
open CountCompiler CountCompiler.Sharp CountCompiler.Sharp.Tally NativeDfsControl

def stream : Code 10 4 := ⟨0,3,fun p s => if p=0 then
  if s.present then .move ⟨0,.right,fun i => if i=6 ∧ s.value=true then .right else .stay,none⟩
  else .move ⟨3,.stay,fun _ => .stay,none⟩ else .stop⟩
def program : Piece 10 := (Piece.ofCode stream).thenDo (.arith BinaryCounter.numeral)
def device := warm program
def port : Fin device.k := Counter.port 10

theorem digit_ (l t : Word) (e : ℕ) (b : Bool) (A : Word→Bool) :
    tick stream (Fields.word (l++b::t)) A (row 0 l.length e)=row 0 (l.length+1) (e+b.toNat) := by
  cases b <;> simp +decide [tick,stream,row,snapshot,Tagged.at_first,edit,Move.int,Move.nat,displacement,regs]
  all_goals funext i;by_cases h:i=6 <;>simp [h,regs]

theorem summed_ (l ys : Word) (e : ℕ) (A : Word→Bool) :
    steps stream (Fields.word (l++ys)) A (row 0 l.length e) ys.length =
      row 0 (l.length+ys.length) (e+ys.count true) := by
  induction ys generalizing l e with
  | nil => simp [steps]
  | cons b bs ih =>
    have first := digit_ l bs e b A
    have next := ih (l++[b]) (e+b.toNat)
    rw [List.length_cons,show bs.length+1=1+bs.length by omega,add_steps]
    simp only [steps] at first ⊢
    rw [first]
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at next
    apply next.trans;congr 1
    · omega
    · cases b <;> simp [Nat.add_assoc,Nat.add_comm 1]

theorem file (ys : Word) (k : ℕ) (size_ : ys.length=2^k) :
    let P := 2^k*foldCost k
    ∃ t ≤ P, FileCall.Returns device port (Fields.word ys) (Fields.word (Fields.natField (ys.count true))) t P := by
  let x := Fields.word ys
  let n := ys.count true
  let d : Data 10 := ⟨ys.length,regs n,[]⟩
  have blank : RawWriter.sourceCell x (ys.length:ℤ) 1=false := after_cell _
  have end_ : tick stream x (fun _ => false) (row 0 ys.length n)=d.atPC 3 := by
    simp +decide [tick,stream,row,snapshot,d,Data.atPC,edit,Move.int,Move.nat,displacement,blank]
  have read_ : Runs (.ofCode stream) x (fun _=>false) Data.empty d (ys.length+1) := by
    refine ⟨(3:Fin 4),ys.length+1,le_rfl,?_,rfl⟩
    have a := summed_ [] ys 0 (fun _ => false)
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at a
    have start_ : Data.empty.atPC (0:Fin 4)=row 0 0 0 := by
      change (⟨0,0,fun _=>0,[]⟩:Counter.State 10 4)=_;unfold row;congr 1;funext i;simp [regs]
    change tick stream x _ (steps stream x _ (Data.empty.atPC (0:Fin 4)) ys.length)=_
    rw [start_,show steps stream x _ (row 0 0 0) ys.length=_ from a];exact end_
  obtain ⟨t,ht,run_⟩ := numeral_fast (bank n) []
  have e := run_arith x (fun _=>false) (ys.length:ℕ) run_
  have middle_ : (bank n).reg 6=n := rfl
  rw [middle_] at ht
  simp only [stage_clean,middle_,List.nil_append] at e
  have full := run_join read_ e
  obtain ⟨u,lu,stop,home,bytes⟩ := warmed full
  change u≤ys.length+1+1+t+(Fields.natField n).length+4 at lu
  have rough := fold_bound ys k size_
  change 3*ys.length+2+numberFee n (Fields.width n)+(Fields.natField n).length+4≤_ at rough
  have paid : u≤2^k*foldCost k := by omega
  exact ⟨u,paid,NativeDfsControl.Files.space_mono (FileCall.from_clock device port _ _ u ⟨stop,home,bytes⟩) paid⟩

end Paper7.NormalBarrier.QuotientRecovery.FlagCount

#print axioms Paper7.NormalBarrier.QuotientRecovery.FlagCount.file
