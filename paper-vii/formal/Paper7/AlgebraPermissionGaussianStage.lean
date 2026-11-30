import Paper7.AlgebraPermissionGaussianCommit
import Paper7.AlgebraPermissionGaussianTypedSchur
import Paper7.AlgebraPermissionGaussianScanKeep

/-! A complete round has just the source dimension, original capacity,
word precision, tape offset and public one-register as parameters.
The printer emits all scans, both squares, and the state updates. -/
namespace Paper7.PermissionGaussianStage
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianOffsets PermissionGaussianRectangle PermissionGaussianPivotPhase PermissionGaussianPivotTable

def column (w n s i:ℕ):=addr w (matrix w s) (n+1) i 0
def scan (k N n s:ℕ):List Row:=let w:=k+1
  PermissionGaussianPivotTable.code_ w (scan_ w N s) (n+1) (column w n s)
def swap (k N n s:ℕ):List Row:=let w:=k+1;let c:=scan_ w N s
  PermissionGaussianSwapTable.code_ w n (matrix w s) (flags w c (n+1)) (swap_ w N s)
def commit (k N n s one:ℕ):List Row:=let w:=k+1;let c:=scan_ w N s
  PermissionGaussianCommit.code_ w s (prefix_ w c (n+1)) (flags w c (n+1)) (swap_ w N s) one (s+stride w N)
def schur (k N n s:ℕ):List Row:=let w:=k+1
  PermissionGaussianSchurTable.code_ k n (swap_ w N s) s (matrix w (s+stride w N))
def code_ (k N n s one:ℕ):List Row:=scan k N n s++swap k N n s++commit k N n s one++schur k N n s

def emit (k N n s one:Term u):Family u:=
  let w:=k.plus (.constant 1);let dim:=n.plus (.constant 1)
  let old:=matrixT w s;let c:=scanT w N s;let a:=swapT w N s;let d:=s.plus (strideT w N)
  let found:=prefT w c dim;let first:=flagT w c dim
  let col:=PermissionGaussianSchurTable.atT w.up old.up dim.up (.var (Fin.last u)) (.constant 0)
  .seq (.seq (.seq (PermissionGaussianPivotTable.emit w c dim col)
    (PermissionGaussianSwapTable.emit w n old first a))
    (PermissionGaussianCommit.emit w s found first a one d))
    (PermissionGaussianSchurTable.emit k n a s (matrixT w d))

theorem printed (k N n s one:Term u) (v:Fin u→ℕ):(emit k N n s one).rows v=
    code_ (k.eval v) (N.eval v) (n.eval v) (s.eval v) (one.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianPivotTable.printed,PermissionGaussianSwapTable.printed,
    PermissionGaussianCommit.printed,PermissionGaussianSchurTable.printed,PermissionGaussianSchurTable.atT,
    stride_eval,matrixT,liveT,swapT,scanT,capT,flagT,prefT,Term.plus,Term.times_value,Term.lifted,Term.eval,
    Bin.eval,extend,Fin.lastCases_last,code_,scan,swap,schur,commit,matrix,cap,scan_,swap_,flags,prefix_]
  rfl

theorem col_fit (w N n s:ℕ) (dim:n+1≤N) (i:ℕ) (hi:i<n+1):column w n s i+w≤scan_ w N s:=
  (bounded hi (show 0<n+1 by omega) w _).trans (original_fit w s dim)

theorem room (w N n s:ℕ) (dim:n+1≤N):
    swap_ w N s+w≤s+stride w N ∧ flags w (scan_ w N s) (n+1)<s+stride w N ∧ odd w s<s+stride w N:=by
  have one:w≤w*((n+1)*(n+1)):=calc w=w*1:=by simp
                                       _≤_:=Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have f:=swapped_fit w s dim;have h:=flags_fit w s dim
  have c:=step_low w N s;have t:=scan_low w N s;have u:=swap_low w N s
  unfold odd matrix at *;omega

#print axioms printed
#print axioms room
end Paper7.PermissionGaussianStage
