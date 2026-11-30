import Paper7.CountingBitAddress
import Paper7.CircuitOracleCountInitialize
import Paper7.CircuitOracleCountReset
import Paper7.CircuitOracleCountDriver

/-! A fixed physical printer emits a changing binary count-bit index
and the original input, then restores all its temporary counter heads.
There is no artificial exponential padding in these ordinary requests. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits
open Counter Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def reset : Stmt Bool 13:=lift (CountReset.erase (List.finRange 10))
def resetFee (j : ℕ):=(2*(j+Fields.width j)+1)*10+1

theorem reset_done (n j : ℕ) (out : Word):
    ∃t≤resetFee j,Does reset (bank n j 0 (temp j (Fields.width j) out)) t
      (bank n j 0 (empty out)):=by
  have bound (i : Fin 10) : (temp j (Fields.width j) out).reg i≤j+Fields.width j:=by
    simp only [temp];split <;> (try split) <;> omega
  obtain ⟨t,ht,done_⟩:=CountReset.cleared_bank (temp j (Fields.width j) out) _ bound
  exact ⟨t,ht,placed done_ n j 0⟩

def writer : Piece 13:=((Piece.arith (CountBank.header [])).thenDo (transfer some)).thenDo (.arith reset)
def writerFee (n j : ℕ):=(leadFee 0 n j+DynamicHeader.price j 0)+1+(2*n+1)+1+resetFee j

theorem header_value (x : ReductionLanguages.Input) (j : ℕ):
    beforeInput [] x.1 j++sourceWord x=address x j:=by
  unfold beforeInput opening leading address Relativized.header Fields.unary
  simp only [List.length_nil,List.replicate_zero,List.nil_append,
    List.length_append,Fields.field_size,Fields.bits,List.length_ofFn,sourceWord]
  rw [show 2*Fields.width j+1+x.1=x.1+(2*Fields.width j+1) by omega,
    List.replicate_add]
  simp only [List.replicate_add,List.replicate_one,List.cons_append,List.nil_append,List.append_assoc]

theorem written (x : ReductionLanguages.Input) (j : ℕ) (A : Word→Bool):
    Runs writer x A (start x.1 j) {(start x.1 j) with word:=address x j} (writerFee x.1 j):=by
  let n:=x.1
  let B:=Fields.width j
  let before:=beforeInput [] n j
  obtain ⟨h,hb,header_⟩:=header_done [] n j
  have H:=run_more (run_arith x A (0:ℤ) header_) hb
  have body:=copy_run x A (bank n j 0 (temp j B before)).reg before rfl some
  rw [List.filterMap_some] at body
  obtain ⟨v,vb,last⟩:=reset_done n j (before++sourceWord x)
  have end_:=run_more (run_arith x A (0:ℤ) last) vb
  have path:=run_join (run_join H body) end_
  have word_ : before++sourceWord x=address x j:=header_value x j
  rw [word_] at path
  exact path

theorem local_writer : Streams.Local writer.code:=
  Streams.local_link
    (Streams.local_link (Streams.local_arith _)
      (Streams.local_link (CountDriver.scan_local _ _) (CountDriver.rewind_local _)))
    (Streams.local_arith _)

#print axioms written
end Paper7.CircuitLanguages.Relativized.CountBits
