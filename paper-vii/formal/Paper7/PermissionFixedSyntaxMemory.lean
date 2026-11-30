import Paper7.PermissionFixedSyntaxScan
import Paper7.CircuitLanguageResidueVerdict

/-! Execution of even a malformed record preserves the actual opcode bank.
The final consistency scan sees every original field. -/
namespace Paper7.PermissionFixedSyntaxMemory
open PermissionFixedSyntax PermissionFixedOpcodeTable PermissionFixedGateStep PermissionFixedProgramRun PermissionFixedProgramOutput PermissionFixedProgramMachine
open PermissionBareRecordRelation WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat NativeBinary BooleanTree
open CircuitLanguages.Preparation CircuitLanguages.Preparation.ResidueVerdict
theorem unchanged (q:Rel d) (dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    agree (dst.eval v) (rows 0 m (((q.compile dst).source dst).rows v)) m:=by
  have a:=q.compiled dst v m
  exact (ResidueVerdict.formula _ (q.compile dst) dst v m a.1 le_rfl m (fun _ _=>rfl)).2
theorem segment_keeps (S B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (k:ℕ):
    agree (R (S.eval v) (B.eval v)) (rows 0 m (segment S B v k)) m:=by
  induction k with
  | zero=>intro i hi;rfl
  | succ k prev=>
    let z:=extend v k;let old:=rows 0 m (segment S B v k)
    let dst:=dest S.up B.up index
    have check:=unchanged (raw S.up B.up index) dst z old
    have at_:dst.eval z=R (S.eval v) (B.eval v)+k:=by rw [(terms S.up B.up index z).2.2.2,Term.lifted,Term.lifted,index_value]
    intro i hi;change rows 0 m ((List.range (k+1)).flatMap _) _=_;rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    exact (check i (by rw [at_];omega)).trans (prev i hi)
theorem final (S B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let s:=S.eval v;let b:=B.eval v;let bank:=rows 0 m ((program S B).rows v);let out:=rows 0 m ((kernel S B).rows v)
    agree (R s b) out bank:=by
  dsimp only
  let s:=S.eval v;let b:=B.eval v;let bank:=rows 0 m ((program S B).rows v);let mid:=rows 0 bank (segment S B v s)
  have left:=segment_keeps S B v bank s
  have right:=unchanged (selection S B) (dest S B S) v mid
  have dv:=(terms S B S v).2.2.2
  intro j hi
  change rows 0 m (((program S B).rows v++segment S B v s)++(lastStep S B).rows v) _=_
  rw [rows_append,rows_append]
  exact (right j (by rw [dv];omega)).trans (left j hi)
theorem opcodes (S B:Term d) (v:Fin d→ℕ) (desc:Desc (S.eval v)) (x:Fin (S.eval v)→Bool) (bytes:B.eval v=UniversalCodec.width (S.eval v)):
    let s:=S.eval v;let b:=B.eval v;let m:=memory (PermissionFixedProgramBytes.file s (UniversalCodec.width s) desc x)
    let out:=rows 0 m ((kernel S B).rows v)
    ∀i:Fin (s+1),∀c<size s,out (start s b+i.val*size s+c:ℕ)=decide (FiniteThreshold.number (desc i)=c):=by
  dsimp only
  let s:=S.eval v;let b:=B.eval v;let m:=memory (PermissionFixedProgramBytes.file s (UniversalCodec.width s) desc x)
  let p:=rows 0 m ((program S B).rows v);let out:=rows 0 m ((kernel S B).rows v)
  have eq:=final S B v m;have z:=PermissionFixedOpcodeTable.computed S B v m
  intro i c hc
  change c<size s at hc
  have ix:i.val<s+1:=i.isLt
  have safe:start s b+i.val*size s+c<R s b:=by
    have t:=Nat.mul_le_mul_right (size s) ix;rw [Nat.succ_mul] at t;unfold R;omega
  have source:=PermissionFixedProgramBytes.code_ s (UniversalCodec.width s) desc x i
  have key:=z.2 i.val (by have:=i.isLt;omega) c hc
  change b=UniversalCodec.width s at bytes
  change p (start s b+i.val*size s+c:ℕ)=decide (ResidueSlices.number m (i.val*b) b=c) at key
  have read_:ResidueSlices.number m (i.val*b) b=FiniteThreshold.number (desc i):=by rw [bytes];exact source
  rw [read_] at key;exact (eq _ safe).trans key
#print axioms opcodes
end Paper7.PermissionFixedSyntaxMemory
