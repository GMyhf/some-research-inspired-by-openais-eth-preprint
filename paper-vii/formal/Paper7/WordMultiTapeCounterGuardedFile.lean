import Paper7.WordMultiTapeCounterStreamRows
import Paper7.WordMultiTapeCounterOutputRebase
import Paper7.CircuitLanguageFamilyFilePublic

/-! A two-pass ordinary producer can write a complete guarded program:
its actual row records precede its actual fetch/conditional-emit pairs.
Rewind and execution costs are charged to the two physical input passes. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt Interpreter RecordSource CircuitLanguages.Preparation

theorem guarded_run (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k)
    (fc:∀x,(f x).size<2^r) (gc:∀x,(g x).size<2^u) (xs : List X) (mem : ℤ→Bool) (rs : List Row) (pairs : List (ℕ×ℕ))
    {middle final_ : Store Sym k} (one:Pass f (zero Sym k) xs a middle) (two:Pass g middle xs b final_)
    (bytes:final_.out=RecordSource.file (records rs pairs)):
    let result:=Guarded.fields (rows 0 mem rs) 0 pairs
    ∃t,t≤8*(a+xs.length+b+2)+19 ∧ let R:=run (evaluator r u alpha f g) (source r u k alpha xs mem) t
      let port:=(Physical.Producer.rear (k+1)).slot 4
      R.head port=result.length ∧ (∀i:Fin result.length,R.tape port i.val 0=result.get i) ∧
      (evaluator r u alpha f g).table.get (code (read R))=none:=by
  let G:=producer r u alpha f g
  let C:=start r u k alpha xs
  let program:=records rs pairs
  let terminal:=snapshot u alpha byte StreamCode.empty g xs xs.length final_
  obtain ⟨t,ht,heads,write,halt⟩:=physical r u alpha byte StreamCode.empty byte_blank f g fc gc xs one two
  have end_ : (run G C t).head (Fin.last (k+1))=(RecordSource.file program).length:=by
    change (run G C t).head=terminal.head at heads
    rw [heads,←bytes];simp [terminal,snapshot,frame,Cursors.frame,state,Store.atPC]
  have data (z : ℤ) (j : Fin 7):(run G C t).tape (Fin.last (k+1)) z j.castSucc=Printer.symbol (sym StreamCode.empty (RecordSource.file program) z) j:=by
    change (run G C t).tape=terminal.tape at write
    rw [write,←bytes];simp [terminal,snapshot,frame,Cursors.frame,driver,compiler,byte,state,Store.atPC]
  obtain ⟨n,fee,_,out,bits,finish⟩:=Physical.Producer.attached G C program mem t (StreamCode.live_records _ _) end_ data halt
  obtain ⟨where_,values⟩:=FamilyFile.emitted rs pairs mem
  have oneLen:=one.output_length;have twoLen:=two.output_length
  change _ ∧ middle.out.length≤0+a at oneLen
  rw [bytes] at twoLen
  have steps:=(size_cost program).2
  change (StreamCode.ops program).length≤2*(RecordSource.file program).length at steps
  have charge:=StreamCode.price_bound program
  change _ ∧ (RecordSource.file program).length≤middle.out.length+b at twoLen
  exact ⟨n,by omega,out.trans where_,fun i=>(bits i.val).trans (values i),finish⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.guarded_run
