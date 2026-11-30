import Paper7.FourCloneMomentJointWidth
import Paper7.FourCloneMomentClearedSize

/-! Charge word size before any multiplication by a possibly vanishing
private moment. The bounds hold for each prefix of the natural folds. -/
noncomputable section
namespace Paper7.FourCloneMoment.Joint
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision ProbeDerivative MarkedRows
open scoped BigOperators Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
  (k:Fin B) (u:Tile 0) (b:ℕ) (off:src s k u≠dst s k u) (ord:b+1≤2^a)
  (Llim:2^a≤m_ G) (load:B*2^a≤3*m_ G) (thick:129024*(NativePhysicalSlots.Packing.classes a)^2≤m_ G)
include load in
theorem baseline_prefix (A:Finset (Fin r)):(∏j∈A,CNF.baseNat G reg σ F O j)≤2^(7*m_ G*r):=by
  have bound:=Finset.prod_le_prod (s:=A) (fun (_:Fin r) _=>Nat.zero_le _) (fun j _=>start G reg σ F O load j)
  have size:A.card≤r:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Finset.prod_const,←pow_mul] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ size))
include room pr off ord thick in
theorem gap_prefix (I:Finset (rows_ O.tiles s k u)):(∏i∈I,(Drow O.tiles s live k u i)^(b+1))≤2^(m_ G):=by
  have pos (i:rows_ O.tiles s k u):0<(Drow O.tiles s live k u i)^(b+1):=pow_pos (gap_real O.tiles s live room pr k u off i).2.1 _
  exact (power_product I _ pos).trans (den_small G reg σ F O s live room pr k u b off ord thick)
include room pr sep off ord Llim load thick in
theorem sum_prefix (I:Finset (rows_ O.tiles s k u)):(∑i∈I,rowAmount G reg σ F O s live k u b i)≤2^(13*m_ G+2):=by
  have bound:=Finset.sum_le_sum (s:=I) (fun i _=>amount_small G reg σ F O s live room pr sep k u b off i ord Llim load thick)
  have size:I.card≤m_ G:=(Finset.card_le_univ I).trans ((row_count O.tiles s k u).trans Llim)
  have lo:I.card≤2^(m_ G):=size.trans Nat.lt_two_pow_self.le
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  apply bound.trans ((Nat.mul_le_mul_right _ lo).trans_eq _)
  rw [←pow_add];congr 1;omega
def widthCap (m p r:ℕ):=p+(13+7*r)*m+4
include room pr sep off ord Llim load thick in
theorem joint_prefix (p v:ℕ) (size:v<2^p) (A:Finset (Fin r)) (I:Finset (rows_ O.tiles s k u)):
    (∑i∈I,rowAmount G reg σ F O s live k u b i)*(v*∏j∈A,CNF.baseNat G reg σ F O j)<2^(widthCap (m_ G) p r):=by
  have raw:=Nat.mul_le_mul (sum_prefix G reg σ F O s live room pr sep k u b off ord Llim load thick I)
    (Nat.mul_le_mul size.le (baseline_prefix G reg σ F O load A))
  rw [←pow_add,←pow_add] at raw
  apply raw.trans_lt;apply Nat.pow_lt_pow_right (by decide);unfold widthCap;ring_nf;omega
end Paper7.FourCloneMoment.Joint
#print axioms Paper7.FourCloneMoment.Joint.joint_prefix
