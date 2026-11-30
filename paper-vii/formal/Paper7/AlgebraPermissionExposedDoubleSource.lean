import Paper7.AlgebraPermissionExposedDoubleWire
import Paper7.AlgebraPermissionExposedBatchSource

/-! An actual source file supplies its own cursor table and rank map.
Every selected occupied bit comes from one of the two native fields of
the same sample. Padding and both empty cases emit nothing. -/
namespace Paper7.PermissionExposedDoubleSource
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedQueryBatch PermissionExposedDoubleWire PermissionExposedQueryWire
  PermissionExposedPairStream PermissionTransferTables PermissionTransferGeneratedTables
  NativeBinary NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedBatchSource (base startT start_eval source_total)
open PermissionExposedBatchWire (mono_rows full all_)
open scoped Classical

def extentT (n:Term 7) (A:Term d):=(nrowsT A).times (PermissionExposedDoubleFrame.cellsT n A)
def halfT (k:Term d):=((Term.constant 3).times k).plus (.constant 1)
def countT (n:Term 7) (A:Term d):=(nrowsT A).times ((halfT (boundT A)).plus (halfT (PermissionExposedHostBudget.upperT n A)))
def capT (n:Term 7) (A:Term d):=(startT A).plus (extentT n A)
theorem extent_eval (n:Term 7) (A:Term d) (v:Fin d→ℕ):(extentT n A).eval v=extent n (A.eval v):=by
  rw [extentT,Term.times_value,size_eval,PermissionExposedDoubleFrame.cells_eval];rfl
theorem count_eval (n:Term 7) (A:Term d) (v:Fin d→ℕ):(countT n A).eval v=count n (A.eval v):=by
  simp only [countT,halfT,count,width_,Term.times_value,size_eval,Term.plus,Term.eval,Bin.eval,evaluated,PermissionExposedHostBudget.upper_eval]
theorem cap_eval (n:Term 7) (A:Term d) (v:Fin d→ℕ):(capT n A).eval v=base (A.eval v)+extent n (A.eval v):=by
  change (startT A).eval v+(extentT n A).eval v=_
  rw [start_eval,extent_eval]

def padded (P:Family 7) (s n:Term 7) (A:Term 4):Family 4:=
  PermissionExposedSentinel.program (fun q=>PermissionExposedDoubleGuard.counted P s n original A q (capT n A))
    (extentT n A) (startT A) false
def program (P:Family 7) (s n:Term 7) (A:Term 4):Family 4:=.seq PermissionExposedRankRun.program (padded P s n A)

noncomputable def slots {q:ℕ} (F:CNF (Fin q)) (A:ℕ) (P:Family 7) (s n:Term 7):=
  full (pairs (requests F (total F) P s n) (bytes A) (PermissionExposedHostBudget.upper n A)) (count n A)
theorem computed {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (P:Family 7) (s n:Term 7) (A:Term 4) (v:Fin 4→ℕ)
    (dims:v 0=width q F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=q)
    (bound:∀i,v i≤A.eval v):
    let C:=A.eval v;let ss:=slots F C P s n;let m:=rows 0 (memory (write F)) ((program P s n A).rows v)
    ss.length=count n C ∧ view m (base C) (raw ss).length=raw ss ∧
      selected ss=(requests F (total F) P s n).flatMap wire:=by
  let C:=A.eval v;let h:=total F;let mem:=memory (write F)
  let r:=rows 0 mem (PermissionExposedRankRun.program.rows v);let Q:=requests F h P s n
  let U:=PermissionExposedHostBudget.upper n C
  let ps:=pairs Q (bytes C) U;let K:=count n C;let ss:=full ps K
  have nv:q≤C:=dims.2.2.2 ▸ bound 3
  have nr:F.length≤C:=dims.2.1 ▸ bound 1
  have hh:h≤C:=(source_total F).trans (dims.2.2.1 ▸ bound 2)
  have early:original.end_.eval v≤base C:=term_bound _ v C bound
  have ql:Q.length≤nrow C:=by rw [show Q.length=_ from number F h P s n];split;exact Nat.zero_le _;exact mono_rows hh
  have top:ps.length≤K:=by
    rw [show ps.length=Q.length*width_ (bytes C) U from pair_count ..]
    exact Nat.mul_le_mul_right _ ql
  obtain ⟨size_,bytes_,selected_⟩:=all_ ps K top
  have prior:=from_file F three v dims
  have room:nrow h*PermissionExposedDoubleFrame.cells n C≤extent n C:=Nat.mul_le_mul_right _ (mono_rows hh)
  let xs:=PermissionExposedDoubleGuard.content F P s n C h
  have rb:raw ps=xs:=main_raw F h C P s n
  have num:xs.length≤extent n C:=by rw [←rb,raw_length,←twice];exact Nat.mul_le_mul_left 2 top
  have wrote:=PermissionExposedSentinel.written (fun q=>PermissionExposedDoubleGuard.counted P s n original A q (capT n A))
    (extentT n A) (startT A) false v r xs (original.end_.eval v) ((capT n A).eval v)
    (by rw [start_eval];exact early) (by rw [start_eval,extent_eval,cap_eval]) (by rw [extent_eval];exact num) (by
      intro m keep
      exact PermissionExposedDoubleGuard.measured F three P s n original A (startT A) (capT n A) v m (retained prior keep)
        nv nr hh (by rw [start_eval];exact early) (by rw [start_eval,cap_eval];exact Nat.add_le_add_left room _))
  have enc:raw ss=PermissionExposedSentinel.pad xs ((extentT n A).eval v) false:=by
    rw [bytes_,rb,extent_eval];exact congrArg (fun t=>PermissionExposedSentinel.pad xs t false) (twice n C)
  dsimp only
  refine ⟨size_,?_,selected_.trans (words Q (bytes C) U (fit F h C P s n nv nr hh hh))⟩
  change view (rows 0 mem (PermissionExposedRankRun.program.rows v++(padded P s n A).rows v)) (base C) (raw ss).length=raw ss
  rw [rows_append,enc,←start_eval A v]
  exact wrote.1

#print axioms computed
end Paper7.PermissionExposedDoubleSource
