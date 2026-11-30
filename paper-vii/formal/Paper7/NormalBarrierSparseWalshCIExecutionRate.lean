import Paper7.NormalBarrierSparseWalshCIExecution

/-! Every source read, transform, and sparse iteration is jointly
linear in the compressed grid. The remaining factor is an explicit
polynomial in seed size, word widths, and source evaluation work. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open Condenser Parameters

def executionModel (N k q d w n b m V : ℕ) :=
  let B:=m*d
  setupCap q d w n b m + q*((w+1)*(N*(queryCap w B V+2))) +
    q*((w+1)*((4*B+1)*N+N*(2*(B+1)+w+4+2)+1)) +
    (1+(w+w+1)*(symbolicRound N k q w B (hashCap w B) (readCap B)+1))+1

theorem model_value (q d w n b m k V : ℕ) :
    executeCap q d w n b m k V=executionModel (2^(m*d)) k q d w n b m V := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem total_linear (q d w n b m k V : ℕ) (fits : k≤2^(m*d)) :
    executeCap q d w n b m k V≤2^(m*d)*executionModel 1 1 q d w n b m V := by
  let N:=2^(m*d)
  let F:=fun j=>executionModel j j q d w n b m V
  have diag : executeCap q d w n b m k V≤F N := by
    rw [model_value];change executionModel N k q d w n b m V≤executionModel N N q d w n b m V
    simp only [executionModel,symbolicRound,packCap,pruneCap];gcongr
  have aff : F N+N*F 0=N*F 1+F 0 := by
    simp only [F,executionModel,symbolicRound,symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap]
    ring
  have bot:F 0≤N*F 0:=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  change _≤N*F 1;omega

set_option maxHeartbeats 2000000 in
theorem model_mono (q d w n b m V p : ℕ) (q_ : q≤p) (d_ : d≤p) (w_ : w≤p) (n_ : n≤p)
    (b_ : b≤p) (m_ : m≤p) (v_ : V≤p) :
    executionModel 1 1 q d w n b m V≤executionModel 1 1 p p p p p p p := by
  simp only [executionModel,setupCap,modulusCap,fieldCap,matrixCap,indexCost,queryCap,symbolicRound,
    symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap,hashCap,readCap]
  gcongr

set_option maxHeartbeats 2000000 in
theorem model_degree (p : ℕ) : executionModel 1 1 p p p p p p p≤10^8*(p+1)^12 := by
  simp only [executionModel,setupCap,modulusCap,fieldCap,matrixCap,indexCost,queryCap,symbolicRound,
    symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap,hashCap,readCap]
  ring_nf
  omega

theorem grid_fits (t c w k : ℕ) (tp : 0<t) (kp : 0<k) (kc : k≤2^w) :
    k≤2^(m t c w k*d t c w) := by
  have ent:=entropy kp kc
  have cap:=capacity tp c w k
  have order : b t c w≤d t c w:=by unfold b d;gcongr;omega
  have increasing : (u t c w)^m t c w k≤2^(m t c w k*d t c w) := by
    rw [u,←pow_mul,Nat.mul_comm (m t c w k)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ order)
  exact (show k≤4*k by omega).trans (ent.1.trans (cap.trans increasing))

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.total_linear
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.model_degree
