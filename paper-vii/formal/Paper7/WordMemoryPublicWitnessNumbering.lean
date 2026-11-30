import Paper7.WordMemoryPublicOriginalPins
import Paper7.WordMemoryPublicProcessorStream
import Paper7.WordMemoryForwardWitnessTape

/-! The public flat assignment has exactly the existing CNF variable order:
original registers, chronological row-major replies, every original gate,
and the final registers. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
open Arithmetic GateClauses ProcessorTrace

theorem product_order (f : Fin n × Fin B → α):
    List.ofFn (f ∘ finProdFinEquiv.symm)=(List.ofFn (fun i:Fin n=>List.ofFn (fun j:Fin B=>f (i,j)))).flatten:=by
  rw [List.ofFn_mul];congr 1;congr 1;funext i;congr 1;funext j
  have eq:(⟨i.val*B+j.val,by
    have m:=Nat.mul_le_mul_right B (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at m;have:=j.isLt;omega⟩:Fin (n*B))=finProdFinEquiv (i,j):=by
    apply Fin.ext;change i.val*B+j.val=j.val+B*i.val;ac_rfl
  change f (finProdFinEquiv.symm ⟨i.val*B+j.val,_⟩)=_
  rw [eq,Equiv.symm_apply_apply]

theorem assignment_order (c : Processor s b B) (n : ℕ) (x : State s) (r : Fin n → BitVec B)
    (a : Aux (witnessCircuit c n) → Bool) (o : State s):
    List.ofFn (binding c n x r a o ∘ (numbering c n).symm)=
      ((List.ofFn x++(List.ofFn (fun i:Fin n=>List.ofFn (bits (r i)))).flatten)++
        List.ofFn (a ∘ (numbered (witnessCircuit c n)).symm))++List.ofFn o:=by
  let X:TraceIn s B n ≃ Fin (s+n*B):=((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let A:=numbered (witnessCircuit c n)
  let L:=(X.sumCongr A).trans finSumFinEquiv
  have last:=sum_order L (Equiv.refl _) (Sum.elim (traceInput x r) a) o
  have gates:=sum_order X A (traceInput x r) a
  have bits_:=sum_order (Equiv.refl _) finProdFinEquiv x (fun z:Fin n × Fin B=>bits (r z.1) z.2)
  change List.ofFn (fun i=>Sum.elim (Sum.elim (traceInput x r) a) o (((L.sumCongr (Equiv.refl _)).trans finSumFinEquiv).symm i))=_
  rw [last]
  change List.ofFn (fun i=>Sum.elim (traceInput x r) a (L.symm i))++_=_
  rw [gates]
  change (List.ofFn (fun i=>Sum.elim x (fun z:Fin n × Fin B=>bits (r z.1) z.2) (X.symm i))++_)++_=_
  rw [bits_,product_order];rfl

def bytes (c : Processor s b B) (n : ℕ) (x : State s):=
  List.ofFn ((full c n).run x ∘ (numbering c n).symm)
theorem canonical (c : Processor s b B) (n : ℕ) (x : State s):
    bytes c n x=((List.ofFn x++replyBits c n x)++
      GateClauses.values (witnessCircuit c n) (traceInput x (trueReplies c n x)))++
      List.ofFn (execute c x (fun _=>0) n).finalState:=by
  rw [bytes,full_value,assignment_order,numbered_values]
  rfl
theorem bytes_length (c : Processor s b B) (n : ℕ) (x : State s):(bytes c n x).length=Reply.width c n:=List.length_ofFn
theorem bytes_at (c : Processor s b B) (n : ℕ) (x : State s) (a : Var c n):
    (bytes c n x)[(numbering c n a).val]'(by rw [bytes_length];exact (numbering c n a).isLt)=(full c n).run x a:=by
  simp [bytes]

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness.canonical
