import Paper7.AlgebraPermissionGaussianTables
import Paper7.AlgebraPermissionGaussianPivotTable

/-! A fixed original dimension reserves one common span per round.
The current table, its true pivot flags, its transposition, and the
following denominator and matrix have disjoint persistent ranges. -/
namespace Paper7.PermissionGaussianOffsets
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionGaussianPivotPhase PermissionGaussianPivotTable

def live (w s:ℕ):=s+w
def odd (w s:ℕ):=s+w+1
def matrix (w s:ℕ):=s+w+2
def cap (w N:ℕ):=w*(N*N)
def scan_ (w N s:ℕ):=matrix w s+cap w N
def swap_ (w N s:ℕ):=scan_ w N s+w+6*N+4
def stride (w N:ℕ):=w+2+cap w N+w+6*N+4+cap w N+1

def liveT (w s:Term u):=s.plus w
def oddT (w s:Term u):=(liveT w s).plus (.constant 1)
def matrixT (w s:Term u):=(liveT w s).plus (.constant 2)
def capT (w N:Term u):=w.times (N.times N)
def scanT (w N s:Term u):=(matrixT w s).plus (capT w N)
def swapT (w N s:Term u):=(((scanT w N s).plus w).plus ((Term.constant 6).times N)).plus (.constant 4)
def strideT (w N:Term u):=(((swapT w N (.constant 0)).plus (capT w N)).plus (.constant 1))

theorem cap_le (w:ℕ) (h:n≤N):cap w n≤cap w N:=Nat.mul_le_mul_left w (Nat.mul_le_mul h h)
theorem original_fit (w s:ℕ) (h:n≤N):matrix w s+w*(n*n)≤scan_ w N s:=Nat.add_le_add_left (cap_le w h) _
theorem flags_fit (w s:ℕ) (h:n≤N):flags w (scan_ w N s) n+n≤swap_ w N s:=by
  unfold flags prefix_ swap_;omega
theorem swapped_fit (w s:ℕ) (h:n≤N):swap_ w N s+w*(n*n)≤s+stride w N:=by
  have q:=cap_le w h;unfold cap at q;unfold swap_ scan_ matrix stride cap;omega

theorem scan_low (w N s:ℕ):matrix w s≤scan_ w N s:=Nat.le_add_right ..
theorem swap_low (w N s:ℕ):scan_ w N s≤swap_ w N s:=by unfold swap_;omega
theorem step_low (w N s:ℕ):swap_ w N s<s+stride w N:=by unfold swap_ scan_ matrix stride;omega

theorem stride_eval (w N:Term u) (v:Fin u→ℕ):(strideT w N).eval v=stride (w.eval v) (N.eval v):=by
  simp [strideT,swapT,scanT,matrixT,liveT,capT,stride,cap,Term.plus,Term.times_value,Term.eval,Bin.eval]

#print axioms original_fit
#print axioms swapped_fit
#print axioms stride_eval
end Paper7.PermissionGaussianOffsets
