import Paper7.AlgebraPermissionExposedBatchWire
import Paper7.PermissionBareHeaderProgram

/-! One original formula supplies its own cursor, ranks, occurrence
count and all query bytes. The outer writer clears its working area
on the same machine, including all unused pair slots. -/
namespace Paper7.PermissionExposedBatchSource
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedQueryBatch PermissionExposedBatchWire PermissionExposedQueryWire
  PermissionExposedPairStream PermissionTransferTables PermissionTransferGeneratedTables
  NativeBinary NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def startT (A:Term d):Term d:=feeTerm A (termFee original.end_)
def base (A:ℕ):=(termFee original.end_).eval A
def extentT (A:Term d):=(nrowsT A).times (spanT (boundT A))
def countT (A:Term d):=(nrowsT A).times (((Term.constant 3).times (boundT A)).plus (.constant 1))
def capT (A:Term d):=(startT A).plus (extentT A)
theorem start_eval (A:Term d) (v:Fin d→ℕ):(startT A).eval v=base (A.eval v):=fee_term ..
theorem extent_eval (A:Term d) (v:Fin d→ℕ):(extentT A).eval v=extent (A.eval v):=by
  rw [extentT,Term.times_value,size_eval,size_,evaluated];rfl
theorem count_eval (A:Term d) (v:Fin d→ℕ):(countT A).eval v=PermissionExposedBatchWire.count (A.eval v):=by
  simp only [countT,PermissionExposedBatchWire.count,Term.times_value,size_eval,Term.plus,Term.eval,Bin.eval,evaluated]
theorem cap_eval (A:Term d) (v:Fin d→ℕ):(capT A).eval v=base (A.eval v)+extent (A.eval v):=by
  change (startT A).eval v+(extentT A).eval v=_
  rw [start_eval,extent_eval]

def padded (A:Term 4):Family 4:=
  PermissionExposedSentinel.program (fun q=>PermissionExposedGuardBatch.counted original A q (capT A)) (extentT A) (startT A) false
def program (A:Term 4):Family 4:=.seq PermissionExposedRankRun.program (padded A)

theorem source_total {n:ℕ} (F:CNF (Fin n)):total F≤(write F).length:=by
  let b:=width n F.length
  have pos:=Nat.le_mul_of_pos_right (total F) (by omega:0<b+2)
  rw [PermissionIndexedFile.length];change _≤3*b+1+F.length+total F*(b+2);omega

noncomputable def slots {n:ℕ} (F:CNF (Fin n)) (A:ℕ):=
  full (pairs (files F (total F)) (bytes A)) (PermissionExposedBatchWire.count A)
theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (A:Term 4) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n)
    (bound:∀i,v i≤A.eval v):
    let C:=A.eval v;let s:=slots F C;let m:=rows 0 (memory (write F)) ((program A).rows v)
    s.length=PermissionExposedBatchWire.count C ∧ view m (base C) (raw s).length=raw s ∧
      selected s=(files F (total F)).flatMap word:=by
  let C:=A.eval v;let h:=total F;let mem:=memory (write F)
  let r:=rows 0 mem (PermissionExposedRankRun.program.rows v);let Q:=files F h
  let ps:=pairs Q (bytes C);let K:=PermissionExposedBatchWire.count C;let s:=full ps K
  have nv:n≤C:=dims.2.2.2 ▸ bound 3
  have nr:F.length≤C:=dims.2.1 ▸ bound 1
  have hh:h≤C:=(source_total F).trans (dims.2.2.1 ▸ bound 2)
  have early:original.end_.eval v≤base C:=term_bound _ v C bound
  have top:ps.length≤K:=by
    rw [show ps.length=Q.length*(3*bytes C+1) from pair_count ..]
    exact Nat.mul_le_mul_right _ (before F h C hh)
  obtain ⟨size_,bytes_,selected_⟩:=all_ ps K top
  have prior:=from_file F three v dims
  have room:nrow h*span (bytes C)≤extent C:=Nat.mul_le_mul_right _ (mono_rows hh)
  let xs:=PermissionExposedGuardBatch.content F C h
  have rb:raw ps=xs:=main_raw F C h
  have num:xs.length≤extent C:=by rw [←rb,raw_length,←twice];exact Nat.mul_le_mul_left 2 top
  have wrote:=PermissionExposedSentinel.written (fun q=>PermissionExposedGuardBatch.counted original A q (capT A))
    (extentT A) (startT A) false v r xs (original.end_.eval v) ((capT A).eval v)
    (by rw [start_eval];exact early) (by rw [start_eval,extent_eval,cap_eval]) (by rw [extent_eval];exact num) (by
      intro m keep
      exact PermissionExposedGuardBatch.measured F three original A (startT A) (capT A) v m (retained prior keep)
        nv nr hh (by rw [start_eval];exact early) (by rw [start_eval,cap_eval];exact Nat.add_le_add_left room _))
  have enc:raw s=PermissionExposedSentinel.pad xs ((extentT A).eval v) false:=by
    rw [bytes_,rb,extent_eval];exact congrArg (fun t=>PermissionExposedSentinel.pad xs t false) (twice C)
  dsimp only
  refine ⟨size_,?_,selected_.trans (words Q (bytes C) (fit F h C nv nr hh hh))⟩
  change view (rows 0 mem (PermissionExposedRankRun.program.rows v++(padded A).rows v)) (base C) (raw s).length=raw s
  rw [rows_append,enc,←start_eval A v]
  exact wrote.1

#print axioms computed
end Paper7.PermissionExposedBatchSource
