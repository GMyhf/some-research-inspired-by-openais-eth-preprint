import Paper7.FourCloneMomentTargetPacket

/-! Project each original literal row to its constant part and its
single designated first derivative. All nondesignated factors need
only their actual value at the zero probe, because the designated
mode has zero constant coefficient. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativeCauchy TruncatedProbeMenu NativePackets NativeTiles ModeLabels
open SelectedRows SelectedPacket NativePacketSum TrivSqZeroExt
open scoped Classical BigOperators Polynomial DualNumber
def forget:D→+*ℚ:=(fstHom ℚ ℚ ℚ).toRingHom
theorem fstKernel {m:ℕ} (o t d:Word m):forget (probe D o t d ε)=probe ℚ o t d 0:=by
  rw [←rational_kernel o t d];change (localKernel ℚ o t d).coeff 0=probe ℚ o t d 0
  rw [Polynomial.coeff_zero_eq_eval_zero,probe_eval]
variable {a B g n:ℕ} {P:Layout a B} (L:TileMap P 0 g) (s:Symbols B g) (live:0<a)
variable (k:Fin B) (h:Fin g) (x:PBits L k h)
theorem local_head (i:Fin (L.rows k h)):
    forget (localVal L s (Kernel.last a) (ε:D) k h i x.2)=localVal L s (Kernel.last a) (0:ℚ) k h i x.2:=by
  unfold localVal;simp only [map_sum,apply_ite forget,map_zero]
  apply Finset.sum_congr rfl;intro u _;split
  · unfold tileValue;simp only [map_sum,map_mul,weights,fstKernel,bitR,apply_ite forget,map_one,map_zero]
  · rfl
theorem leg_head (i:Fin (L.rows k h)):
    forget (Mode.ordinaryLeg L s (Kernel.last a) (ε:D) k h x i)=Mode.ordinaryLeg L s (Kernel.last a) (0:ℚ) k h x i:=by
  unfold Mode.ordinaryLeg;cases e:x.1 i <;>simp [local_head L s k h x i]
theorem rows_head:forget (Mode.rows L s (Kernel.last a) (ε:D) k h x)=Mode.rows L s (Kernel.last a) (0:ℚ) k h x:=by
  change forget (∏i,Mode.ordinaryLeg L s (Kernel.last a) (ε:D) k h x i)=∏i,Mode.ordinaryLeg L s (Kernel.last a) (0:ℚ) k h x i
  rw [map_prod];exact Finset.prod_congr rfl (fun i _=>leg_head L s k h x i)
variable (room:1<a) (pr:Printed L s) (u:Tile 0) (b:Fin n) (apart:src s k u≠dst s k u)
def rowGap (p:Fin B) (h:Fin g) (i:Fin (L.rows p h)) (u:Tile 0):ℤ:=gap (Kernel.last a) (FiniteTiles.anchor L live p h i u)
def sign (b:Bool):ℚ:=if b then 1 else -1
def weight (k:Fin B) (u:Tile 0) (b:ℕ) (i:Fin (L.rows k (dst s k u))):ℚ:=scalar a b (rowGap L live k (dst s k u) i u)
include room pr in
theorem real_leg (X:PBits L k (dst s k u)) (i:Fin (L.rows k (dst s k u))):
    Mode.raisedLeg L s live (Kernel.last a) (ε:D) k (dst s k u) X i (Mode.designated s k u b apart)=
      (inr (sign (X.1 i)*weight L s live k u b.val i):D):=by
  have hz:=gap_sign L s room pr k (dst s k u) i u apart
  have evaluate:=crossing a live (FiniteTiles.anchor L live k (dst s k u) i u) b.val hz.1 hz.2.2
  have exact_:targetCoeff L s live (Kernel.last a) (ε:D) k (dst s k u) i (Mode.designated s k u b apart)=inr (weight L s live k u b.val i):=evaluate
  unfold Mode.raisedLeg;rw [exact_];cases q:X.1 i <;>simp [sign]
include room pr apart in
theorem target_value (X:PBits L k (dst s k u)):
    let g':=dst s k u
    entry L s live (Kernel.last a) (ε:D) (Mode.singleton s k u b) k g' X=
      (inr (∑i,(sign (X.1 i)*weight L s live k u b.val i)*∏j∈Finset.univ.erase i,Mode.ordinaryLeg L s (Kernel.last a) (0:ℚ) k g' X j):D):=by
  dsimp only
  rw [Mode.real_target L s live (Kernel.last a) (ε:D) k u b apart]
  change (∑i,_)=inr (∑i,_)
  rw [TrivSqZeroExt.inr_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [real_leg L s live k room pr u b apart X i]
  apply TrivSqZeroExt.ext
  · simp
  · change 0*_+(sign (X.1 i)*weight L s live k u b.val i)*forget (∏j∈Finset.univ.erase i,Mode.ordinaryLeg L s (Kernel.last a) (ε:D) k (dst s k u) X j)=_
    rw [zero_mul,zero_add,map_prod];simp_rw [leg_head];rfl
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.target_value
