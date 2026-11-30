import Paper7.CircuitLanguageExactWidthSharpCountDigits
import Paper7.CircuitLanguageBatchFold

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Tally
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def regs (e : ℕ) (i : Fin 10):=if i=6 then e else 0
def row (p : Fin 4) (pos e : ℕ):Counter.State 10 4:=⟨p,pos,regs e,[]⟩
def scan : Code 10 4:=⟨0,3,fun p s=>
  if p=0 then if s.present then .move ⟨1,.right,fun _=>.stay,none⟩ else .move ⟨3,.stay,fun _=>.stay,none⟩
  else if p=1 then .move ⟨2,.right,fun i=>if i=6 ∧ s.value=true then .right else .stay,none⟩
  else if p=2 then .move ⟨0,.right,fun _=>.stay,none⟩ else .stop⟩
def code_:Piece 10:=(Piece.ofCode scan).thenDo (.arith BinaryCounter.numeral)
def tallier:=warm code_
def tallyPort:Fin tallier.k:=Counter.port 10

theorem marker (l t : Word) (e : ℕ) (A : Word→Bool):
    tick scan (Fields.word (l++true::t)) A (row 0 l.length e)=row 1 (l.length+1) e:=by
  simp +decide [tick,scan,row,snapshot,Tagged.at_first,edit,Move.int,Move.nat,displacement]
theorem digit (l t : Word) (e : ℕ) (b : Bool) (A : Word→Bool):
    tick scan (Fields.word (l++b::t)) A (row 1 l.length e)=row 2 (l.length+1) (e+b.toNat):=by
  cases b <;>simp +decide [tick,scan,row,snapshot,Tagged.at_first,edit,Move.int,Move.nat,displacement,regs]
  all_goals funext i;by_cases h:i=6 <;>simp [h,regs]
theorem delimiter (x : Input) (i e : ℕ) (A : Word→Bool):tick scan x A (row 2 i e)=row 0 (i+1) e:=by
  simp +decide [tick,scan,row,edit,Move.int,Move.nat,displacement]

theorem singleton_ (l t : Word) (e : ℕ) (b : Bool) (A : Word→Bool):
    steps scan (Fields.word (l++(Scratch.Map.record [b]++t))) A (row 0 l.length e) 3=row 0 (l.length+3) (e+b.toNat):=by
  let x:=Fields.word (l++true::b::false::t)
  have a:tick scan x A (row 0 l.length e)=row 1 (l.length+1) e:=marker l _ e A
  have d:=digit (l++[true]) (false::t) e b A
  simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at d
  change tick scan x A (tick scan x A (tick scan x A (row 0 l.length e)))=_
  rw [a,d,delimiter]

theorem summed (l : Word) (ys : List Bool) (e : ℕ) (A : Word→Bool):
    steps scan (Fields.word (l++Batch.encoded ys)) A (row 0 l.length e) (3*ys.length)=
      row 0 (l.length+3*ys.length) (e+ys.count true):=by
  induction ys generalizing l e with
  | nil=>simp [steps]
  | cons b bs ih=>
    have first:=singleton_ l (Batch.encoded bs) e b A
    have next:=ih (l++Scratch.Map.record [b]) (e+b.toNat)
    change steps scan (Fields.word (l++(Scratch.Map.record [b]++Batch.encoded bs))) A _ (3*(bs.length+1))=_
    rw [show 3*(bs.length+1)=3+3*bs.length by omega,add_steps,first]
    rw [List.length_append,show (Scratch.Map.record [b]).length=3 from rfl,List.append_assoc] at next
    apply next.trans;congr 1
    · simp;omega
    · cases b <;> simp [Nat.add_assoc,Nat.add_comm 1]

def bank (n : ℕ):WordSimulation.MultiTape.CounterCode.Stmt.Store Bool 10:=⟨regs n,[]⟩
theorem stage_clean (n : ℕ) (out : Word):(BinaryCounter.stage (bank n) 0 0 0 0 out).reg=regs n:=by
  funext i;fin_cases i <;>rfl

theorem file (ys : List Bool):
    let n:=ys.count true;let bits:=Fields.natField n
    Decoder.At tallier tallyPort (Fields.word (Batch.encoded ys)) (Fields.word bits)
      (3*ys.length+2+numberFee n (Fields.width n)+bits.length+4):=by
  let q:=Fields.word (Batch.encoded ys);let n:=ys.count true
  let d:Data 10:=⟨3*ys.length,regs n,[]⟩
  have blank:RawWriter.sourceCell q ((3*ys.length:ℕ):ℤ) 1=false:=by rw [←Batch.length];exact after_cell _
  have end_:tick scan q (fun _=>false) (row 0 (3*ys.length) n)=d.atPC 3:=by
    push_cast at blank
    simp +decide [tick,scan,row,snapshot,d,Data.atPC,edit,Move.int,Move.nat,displacement,blank]
  have read_:Runs (.ofCode scan) q (fun _=>false) Data.empty d (3*ys.length+1):=by
    refine ⟨(3:Fin 4),3*ys.length+1,le_rfl,?_,rfl⟩
    have a:=summed [] ys 0 (fun _=>false)
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at a
    have start_:Data.empty.atPC (0:Fin 4)=row 0 0 0:=by
      change (⟨0,0,fun _=>0,[]⟩:Counter.State 10 4)=_;unfold row;congr 1;funext j;simp [regs]
    change tick scan q _ (steps scan q _ (Data.empty.atPC (0:Fin 4)) (3*ys.length))=_
    rw [start_,show steps scan q _ (row 0 0 0) (3*ys.length)=_ from a];exact end_
  obtain ⟨t,ht,run_⟩:=numeral_fast (bank n) []
  have e:=run_arith q (fun _=>false) (3*ys.length:ℕ) run_
  have middle_:(bank n).reg 6=n:=rfl
  rw [middle_] at ht
  simp only [stage_clean,middle_,List.nil_append] at e
  have full:=run_join read_ e
  obtain ⟨t',lt,stop,home,bytes⟩:=warmed full
  refine ⟨t',?_,stop,home,bytes⟩
  change t'≤3*ys.length+1+1+t+(Fields.natField n).length+4 at lt
  change t'≤3*ys.length+2+numberFee n (Fields.width n)+(Fields.natField n).length+4
  omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Tally
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Tally.file

