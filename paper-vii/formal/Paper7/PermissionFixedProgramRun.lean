import Paper7.PermissionFixedGateStep
import Paper7.PermissionFixedProgramBytes

/-! Run every compactly described original instruction in order.
Each old wire refers to its actual earlier physical register. -/
namespace Paper7.PermissionFixedProgramRun
open SharedCircuit UniversalCodec UniversalSemantics PermissionFixedOpcodeTable PermissionFixedGateStep
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeBinary
open CircuitLanguages.Preparation
def table (S B:Term d):Family d:=.each S (step S.up B.up index)
def segment (S B:Term d) (v:Fin d→ℕ) (k:ℕ):=(List.range k).flatMap (fun i=>(step S.up B.up index).rows (extend v i))
theorem prefix_ (S B:Term d) (v:Fin d→ℕ) (s:=S.eval v)
    (hs:S.eval v=s) (b:ℕ) (hb:B.eval v=b) (bank:ℤ→Bool) (x:Fin s→Bool) (desc:ℕ→ℕ)
    (opcodes:∀i≤s,∀c<size s,bank (start s b+i*size s+c:ℕ)=decide (desc i=c))
    (data_:∀i:Fin s,bank (D s b+i.val:ℕ)=x i) {k:ℕ} (p:Program (BoolGate (Fin s)) k) (hk:k≤s)
    (encoded_:∀i<k,desc i=FiniteThreshold.number (rows p i)):
    let out:=Interpreter.rows 0 bank (segment S B v k)
    agree (R s b) out bank ∧ ∀j:Fin k,out (R s b+(k-1-j.val):ℕ)=p.run (BoolGate.interpret x) j:=by
  induction p with
  | empty=>exact ⟨fun _ _=>rfl,fun j=>Fin.elim0 j⟩
  | @push k p g ih=>
    let old:=Interpreter.rows 0 bank (segment S B v k)
    obtain ⟨kept,prior⟩:=ih (by omega) (by intro i hi;rw [encoded_ _ (by omega),UniversalSemantics.rows,if_neg (by omega:i≠k)])
    have code:desc k=number (ofGate g):=by rw [encoded_ _ (by omega),UniversalSemantics.rows,if_pos rfl,bits_number (by omega)]
    have step_:=PermissionFixedGateStep.computed S.up B.up index (extend v k) old s b k
      ⟨(Term.lifted ..).trans hs,(Term.lifted ..).trans hb,index_value ..⟩ g (by omega) x (p.run (BoolGate.interpret x))
      (by
        intro c hc;have boundary:k*size s+c<(s+1)*size s:=by
          have p₀:=Nat.mul_le_mul_right (size s) (show k+1≤s+1 by omega);rw [Nat.succ_mul] at p₀;omega
        have safe:start s b+k*size s+c<R s b:=by unfold R;omega
        exact (kept _ safe).trans ((opcodes k (by omega) c hc).trans (by rw [code])))
      (by intro i;have safe:D s b+i.val<R s b:=by have:=i.isLt;unfold R start D;omega
          exact (kept _ safe).trans (data_ i)) prior
    let last:=Interpreter.rows 0 old ((step S.up B.up index).rows (extend v k))
    have eq:Interpreter.rows 0 bank (segment S B v (k+1))=last:=by
      simp only [segment,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,last,old]
    dsimp only;rw [eq];constructor
    · intro j hj;exact (step_.2 j (by omega)).trans (kept j hj)
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · change last (R s b+(k+1-1-0):ℕ)=_;simpa only [Nat.add_sub_cancel,Nat.sub_zero] using step_.1
      · change last (R s b+(k+1-1-(i.val+1)):ℕ)=p.run (BoolGate.interpret x) i
        have addr:k+1-1-(i.val+1)=k-1-i.val:=by omega
        have pre:R s b+(k-1-i.val)<R s b+k:=by have:=i.isLt;omega
        rw [addr];exact (step_.2 _ pre).trans (prior i)

#print axioms prefix_
end Paper7.PermissionFixedProgramRun
