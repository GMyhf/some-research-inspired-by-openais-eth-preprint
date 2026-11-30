import Paper7.AlgebraPermissionExposedDoubleFile

/-! One fixed physical front end emits just one nonreflected request,
with every signed filler and every native port. Its two fields are generated
from the same zero-length subdivision of the original source. -/
namespace Paper7.PermissionFixedSingleFrame
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedDoubleWire PermissionExposedQueryWire PermissionExposedPairStream
  NativeBinary NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedBatchSource (base startT start_eval source_total)
open scoped Classical
def A:Term 4:=PermissionExposedSourceFlags.L
def cap (n:Term 7) (a:Term d):=(startT a).plus (PermissionExposedDoubleFrame.cellsT n a)
def count_ (n:Term 7) (a:Term d):=(PermissionExposedDoubleSource.halfT (boundT a)).plus
  (PermissionExposedDoubleSource.halfT (PermissionExposedHostBudget.upperT n a))
def program (P:Family 7) (s n:Term 7):Family 4:=.seq PermissionExposedRankRun.program
  (PermissionExposedDoubleFrame.program P s n original A (.constant 0) (.constant 0) (.constant 0) (startT A) (cap n A))
noncomputable def request_ {q:ℕ} (F:CNF (Fin q)) (P:Family 7) (s n:Term 7):Request:=
  (PermissionExposedScheduledSigned.sheet F 0 0 0,PermissionExposedHostData.file F 0 0 0 P s n)
theorem cap_eval (n:Term 7) (a:Term d) (v:Fin d→ℕ):(cap n a).eval v=base (a.eval v)+PermissionExposedDoubleFrame.cells n (a.eval v):=by
  change (startT a).eval v+(PermissionExposedDoubleFrame.cellsT n a).eval v=_
  rw [start_eval,PermissionExposedDoubleFrame.cells_eval]
theorem count_eval (n:Term 7) (a:Term d) (v:Fin d→ℕ):(count_ n a).eval v=width_ (bytes (a.eval v)) (PermissionExposedHostBudget.upper n (a.eval v)):=by
  simp only [count_,PermissionExposedDoubleSource.halfT,width_,Term.plus,Term.eval,Bin.eval,Term.times_value,evaluated,PermissionExposedHostBudget.upper_eval]
theorem computed {q:ℕ} (F:CNF (Fin q)) (three:∀c∈F,c.length≤3) (P:Family 7) (s n:Term 7) (fits:q≤(write F).length):
    let v:=PermissionBareHeader.dims F;let L:=(write F).length;let r:=request_ F P s n
    let ls:=pieces r (bytes L) (PermissionExposedHostBudget.upper n L)
    let m:=rows 0 (memory (write F)) ((program P s n).rows v)
    view m (base L) (raw ls).length=raw ls ∧ ls.length=width_ (bytes L) (PermissionExposedHostBudget.upper n L) ∧ selected ls=wire r:=by
  let v:=PermissionBareHeader.dims F;let L:=(write F).length;let z:Term 4:=.constant 0
  let r:=request_ F P s n;let l:=bytes L;let u:=PermissionExposedHostBudget.upper n L
  let m:=rows 0 (memory (write F)) (PermissionExposedRankRun.program.rows v)
  obtain ⟨bw,rm⟩:=PermissionBareHeader.limits F
  have bounds:∀i,v i≤L:=by intro i;fin_cases i;exact bw.le;exact rm;exact le_rfl;exact fits
  have hv:=source_total F
  have early:original.end_.eval v≤(startT A).eval v:=by rw [start_eval];exact term_bound _ _ _ bounds
  have room:(startT A).eval v+PermissionExposedDoubleFrame.cells n L≤(cap n A).eval v:=by rw [cap_eval,start_eval];rfl
  have out:=PermissionExposedDoubleFrame.written F three P s n original A z z z (startT A) (cap n A) v m
    (from_file F three v ⟨rfl,rfl,rfl,rfl⟩) fits rm hv (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) early room
  have repr:raw (pieces r l u)=PermissionExposedDoubleFrame.bytes_ F L 0 0 0 P s n:=by
    change raw (frame r.1 l++frame r.2 u)=_
    rw [show raw (frame r.1 l++frame r.2 u)=raw (frame r.1 l)++raw (frame r.2 u) from List.flatMap_append,raw_frame,raw_frame];rfl
  have ff:r.1.length≤l:=PermissionExposedSheetBudget.fits F L 0 0 0 fits rm hv (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have gg:=PermissionExposedHostBudget.bound F L 0 0 0 n fits rm hv (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have g:r.2.length≤u:=(view_length ..).le.trans (gg.1.trans gg.2)
  refine ⟨?_,?_,?_⟩
  · rw [repr];change view (rows 0 _ (_++_)) _ _=_;rw [rows_append];have off:(startT A).eval v=base (write F).length:=start_eval A v;rw [←off];exact out.1
  · change (frame r.1 l++frame r.2 u).length=_
    rw [List.length_append,frame_length,frame_length];rfl
  · change selected (frame r.1 l++frame r.2 u)=_
    rw [show selected (frame r.1 l++frame r.2 u)=selected (frame r.1 l)++selected (frame r.2 u) from List.flatMap_append,selected_frame r.1 l ff,selected_frame r.2 u g];rfl
#print axioms computed
end Paper7.PermissionFixedSingleFrame
