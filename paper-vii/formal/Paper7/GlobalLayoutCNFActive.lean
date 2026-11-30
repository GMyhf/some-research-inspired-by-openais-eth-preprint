import Paper7.GlobalLayoutCNFDirect
import Paper7.GlobalLayoutCNFPadDegree
import Paper7.GlobalLayoutCNFPortOrder
import Paper7.NativeMersenneBudgetSchedules

/-! One fixed number of genuine positive units suffices for the native
active-root threshold at every source length. Both sides still have degree
at most three, and the root precision exceeds the ordinary model count. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFActive
open CNFPorts CNFGraph CNFLocal CNFDirect CNFCloning NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open NativeGraphLabels NativeMersenne NativeValueOracle NativeDfsNetwork.PortWords
open scoped Classical
attribute [local irreducible] Prints Computes
def initialPad (L:ℕ):ℕ:=3*2^L
theorem calibrated (L s:ℕ) (ok:initialPad L≤s):3≤s ∧ L≤(s/3).log2:=by
  unfold initialPad at ok
  have power:=Nat.two_pow_pos L
  have room:2^L≤s/3:=(Nat.le_div_iff_mul_le (by decide:0<3)).mpr ((Nat.mul_comm ..) ▸ ok)
  exact ⟨by omega,(Nat.le_log2 (by omega)).mpr room⟩
attribute [irreducible] initialPad
abbrev k:ℕ:=initialPad (Depth.threshold 1)
abbrev padded (p:Form):=CNFPadded.form p k
theorem mass (p:Form) (u:ℕ):u≤all_ (CNFPadded.form p u):=by
  rw [population];have eq:= (PermissionExposedNamedFile.size p.val.F u).2
  change u≤PermissionDiagonalOrder.total (PermissionExposedNamedFile.padded p.val.F u)*2
  change PermissionDiagonalOrder.total (PermissionExposedNamedFile.padded p.val.F u)=PermissionDiagonalOrder.total p.val.F+u at eq
  rw [eq];omega
theorem enough (p:Form):k≤all_ (padded p):=mass p k

theorem small (p:Form) (old:∀i,Fintype.card (Fiber p.val.F i)≤3) (v:Fin ((original p).V+(original p).H)):
    arity (original p).x (original p).y v.val≤3:=by
  refine Fin.addCases (fun i=>?_) (fun j=>?_) v
  · rw [Fin.coe_castAdd,left_arity,degreeWord];exact left_degree p old i
  · rw [Fin.coe_natAdd,right_arity,degreeWord];exact (right_degree p j).le.trans (by decide:2≤3)

def root (p:Form) (old:∀i,Fintype.card (Fiber p.val.F i)≤3) (size_:k≤all_ p):FixedLegal.Original where
  h:=problem p
  C:=1
  bounds:={
    positive:=by exact (by decide:0<3)
    degreeSize:=(calibrated _ _ size_).1
    precision:=Nat.succ_pos _
    jet:=Nat.succ_pos _
    wire:=by change all_ p≤1*all_ p;omega
    left:=fun i=>(left_degree p old i).trans (le_max_left ..)
    right:=fun j=>(right_degree p j).le.trans ((by decide:2≤3).trans (le_max_left ..))}
  active:=by
    change decide (Depth.threshold 1≤(all_ p/3).log2 ∧ NativePrinted.leafThreshold (all_ p) (all_ p/3).log2<all_ p)=true
    apply decide_eq_true;have log:Depth.threshold 1≤(all_ p/3).log2:=(calibrated _ _ size_).2
    refine ⟨log,Budget.ratio_active _ 3 ?_⟩
    have wide:4*131072≤Depth.threshold 1:=by decide
    change 4≤(all_ p/3).log2/131072;omega
  d:=3
  catalog:=canonical p
  degree:=small p old

end Paper7.GlobalLayout.CNFActive
#print axioms Paper7.GlobalLayout.CNFActive.root
