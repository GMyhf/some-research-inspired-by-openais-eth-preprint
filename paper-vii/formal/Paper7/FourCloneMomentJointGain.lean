import Paper7.FourCloneMomentJointReadout
import Paper7.FourCloneMomentPublicMultiplier

/-! Compute the public scalar used by the completed-register decoder with
exactly the same marked marginal scans as the joint evaluator, omitting
its private source-moment computation. -/
noncomputable section
namespace Paper7.FourCloneMoment.Joint
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision DenseIndexed
  ProbeDerivative MarkedRows NaturalWork
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
  (miss:∀v,¬Routing.last_ F (CNF.pinWire G v)) (p:ℕ) (k:Fin B) (u:Tile 0) (b:ℕ)
def gainCode:Paid ℕ:=
  let d:=den G reg σ F O s live k u b;let ker:=kernelMagnitude a p
  let ca:=NaturalWork.power 2 (a+1);let cb:=NaturalWork.power 2 b
  let ys:=collect false Finset.univ (mark G reg σ F O s live p k u b d.val ker.val ca.val cb.val)
  let zs:=collect true ((Finset.univ.erase (dst s k u)).erase (src s k u)) (fun g=>lifted (CNF.baseCode G reg σ F O g p))
  ⟨ys.val*zs.val,d.ops+(kernelTable a p).additions+ca.ops+cb.ops+ys.ops+zs.ops+1⟩
include pr sep miss in
theorem gain_value (baseSize:∀g,CNF.baseNat G reg σ F O g<2^p) (kernelSize:(Kernel.binomial a).natAbs<2^p):
    (gainCode G reg σ F O s live p k u b).val=gain G reg σ F O s live k u b:=by
  unfold gainCode gain;dsimp only
  rw [denominator_value,(power_exact ..).1,(power_exact ..).1,magnitude a p,exact_word p _ kernelSize,(amount _ _).2,(amount _ _).1]
  apply congrArg₂ (·*·)
  · apply Finset.sum_congr rfl;intro i _;unfold mark rowAmount;dsimp only
    rw [gap_value,magnitude_value G reg σ F O s live pr _ sep miss p (baseSize _)]
  · apply Finset.prod_congr rfl;intro j _;unfold lifted;rw [CNF.base_val,exact_word p _ (baseSize j)]
theorem gain_charge:(gainCode G reg σ F O s live p k u b).ops≤ticketOps (Fintype.card (CNF.Wire G)) (2^a) B r a b:=by
  apply le_trans _ (charged G reg σ F O s live p k u b)
  unfold gainCode output;dsimp only;omega
end Paper7.FourCloneMoment.Joint
#print axioms Paper7.FourCloneMoment.Joint.gain_value
#print axioms Paper7.FourCloneMoment.Joint.gain_charge
