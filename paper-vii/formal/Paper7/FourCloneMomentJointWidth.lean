import Paper7.FourCloneMomentActualHeight
import Paper7.FourCloneMomentMarginalInteger

/-! Uniform bounds on intermediate unsigned operands, including a
zero source moment. No bound on a divisor or public gain is inferred
by cancelling that possibly zero moment. -/
noncomputable section
namespace Paper7.FourCloneMoment.Joint
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision ProbeDerivative MarkedRows
open scoped BigOperators Classical
theorem power_product {I:Type} [Fintype I] [DecidableEq I] (S:Finset I) (v:I→ℕ) (positive:∀i,0<v i):
    ∏i∈S,v i≤∏i,v i:=Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun i _ _=>positive i)
theorem value_cap (m c Z old new_:ℕ) (h:old≤Z) (j:new_≤Z) (kernel:c<2^(2*m)) (mass:Z≤2^(7*m)):
    (c+1)*Z+c*new_≤2^(9*m+1) ∧ c*old≤2^(9*m):=by
  have hc:c+1≤2^(2*m):=kernel
  have top:(c+1)*Z≤2^(9*m):=by
    apply (Nat.mul_le_mul hc mass).trans_eq;rw [←pow_add];congr 1;omega
  have small (v:ℕ) (vle:v≤Z):c*v≤2^(9*m):=(Nat.mul_le_mul (Nat.le_succ c) vle).trans top
  refine ⟨(Nat.add_le_add top (small new_ j)).trans_eq ?_,small old h⟩
  rw [pow_succ];omega
theorem row_cap (m L b den c t:ℕ) (room:L≤m) (k:b≤L) (du:den≤2^m) (cc:c≤2^(2*L)) (mag:t≤2^(7*m+1)):
    den*c*(2*L)*2^b*t≤2^(12*m+2):=by
  have C:c≤2^(2*m):=cc.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ room))
  have side:2*L≤2^(m+1):=by rw [pow_succ'];exact Nat.mul_le_mul_left _ (room.trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have bit:2^b≤2^m:=Nat.pow_le_pow_right (by decide) (k.trans room)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul du C) side) bit) mag).trans_eq
  simp only [←pow_add];congr 1;omega
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
  (k:Fin B) (u:Tile 0) (b:ℕ) (off:src s k u≠dst s k u)
abbrev m_:=Fintype.card (CNF.Wire G)
theorem start (load:B*2^a≤3*m_ G) (j:Fin r):
    CNF.baseNat G reg σ F O j≤2^(7*m_ G):=
  Bounds.baseline (CNF.baseline_fit G reg σ F O j) ((Nat.mul_comm ..).trans_le load)
include room pr off in
theorem den_small (ord:b+1≤2^a) (thick:129024*(NativePhysicalSlots.Packing.classes a)^2≤m_ G):
    U O.tiles s live k u b≤2^(m_ G):=by
  have small:=ClearedSize.original_error a (m_ G) thick
  have h:(2^a+1)*(2^a)^2≤12*(2^a+1)^3:=by nlinarith [Nat.zero_le (2^a:ℕ)]
  exact (den_bounds O.tiles s live room pr k u off b ord).2.2.trans (Nat.pow_le_pow_right (by decide) (h.trans small))
include room pr sep off in
theorem amount_small (i:rows_ O.tiles s k u) (ord:b+1≤2^a) (Llim:2^a≤m_ G) (load:B*2^a≤3*m_ G)
    (thick:129024*(NativePhysicalSlots.Packing.classes a)^2≤m_ G):
    rowAmount G reg σ F O s live k u b i≤2^(12*m_ G+2):=by
  let m:=m_ G;let c:=(Kernel.binomial a).natAbs;let t:=MarkedRows.magnitude (Trow G reg σ F O s k u i)
  let d:=U O.tiles s live k u b/(Drow O.tiles s live k u i)^(b+1)
  have dy:=den_small G reg σ F O s live room pr k u b off ord thick
  have th:t≤2^(7*m+1):=by
    rw [pow_succ'];exact (magnitude_real G reg σ F O s live pr _ sep k i).2.2.trans (Nat.mul_le_mul_left _ (start G reg σ F O load _))
  change d*c*2^(a+1)*2^b*t≤_;rw [pow_succ']
  exact row_cap m (2^a) b d c t Llim (by omega) ((Nat.div_le_self ..).trans dy) (Kernel.binomial_size a).le th
end Paper7.FourCloneMoment.Joint
#print axioms Paper7.FourCloneMoment.Joint.value_cap
#print axioms Paper7.FourCloneMoment.Joint.amount_small
