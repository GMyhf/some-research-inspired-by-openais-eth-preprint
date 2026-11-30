import Paper7.FourCloneMomentCubeForms
import Paper7.FourCloneMomentCompleted

/-! The exact product of packet factors at every retained native mode
and every legal (or arbitrary) probe is polynomial in twice each
unshifted spin. Row choices and source exponents are matched by their
actual public destination and source group before the cube sum. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open FinitePrecision NativePackets NativeCauchy NativeTiles NativePacketSum NativeNetwork SelectedRows SelectedPacket ModeLabels FiniteTiles
open scoped Classical BigOperators
variable {I R:Type} [Fintype I] [DecidableEq I] [CommRing R] {N:Net R} {a B r n:ℕ}
    (F:Packing N a B) (O:Ownership F 0 r) (s:Symbols B r) (live:0<a) (printed:Printed O.tiles s)
    (z:R) (β:Address s 0 n) (label:N.E→Option I) (fixed:N.E→Bool)
def patch (x:I→Bool) (e:N.E):Bool:=spin (label e) (fixed e) x
include printed in
omit [Fintype I] [DecidableEq I] in
theorem regular_slots (unshifted:∀e,(label e).isSome=true→¬Routing.last_ F e) (y:Y F.P):
    Represented (fun x:I→Bool=>packetProduct F O s live (Kernel.last a) z β y (patch label fixed x)):=by
  let L:=O.tiles;let t:=Kernel.last a;let tags:=fun p j=>label (F.colWire ⟨p,j⟩)
  let base:=colEquiv F fixed
  let X:=fun (x:I→Bool)=>parts L y (colEquiv F (patch label fixed x))
  have safe(p:Fin B) (j:Fin (F.P.cols p)) (yes:(tags p j).isSome=true):(F.P.colSlot p j).val≠2^a-1:=by
    have h:=unshifted (F.colWire ⟨p,j⟩) yes
    intro eq_;apply h
    exact (congrArg (fun q:Col F.P=>(F.P.colSlot q.1 q.2).val) (F.colWire.symm_apply_apply ⟨p,j⟩)).trans eq_
  unfold packetProduct;apply product;intro p
  have merge(x:I→Bool): (∏g,entry L s live t z β p g (packetBits L g (X x g) p))=_:=merged L s live t z β p (X x)
  change Represented (fun x:I→Bool=>∏g,entry L s live t z β p g (packetBits L g (X x g) p))
  simp_rw [merge]
  apply product;intro g
  let old:=fun (i:Fin (L.rows p g)) (x:I→Bool)=>localVal L s t z p g i (fun j=>physical L tags base p g j x)
  let bit:=fun i:Fin (L.rows p g)=>y p (L.rowAt p ⟨g,i⟩)
  apply paid (β p g) (fun i x=>if bit i then old i x else 1-old i x)
    (fun i v=>if bit i then targetCoeff L s live t z p g i v else -targetCoeff L s live t z p g i v)
    (fun v x=>measurement L p (src s p v.1.val) v.1.val v.2.val (fun j=>physical L tags base p _ j x))
  · intro i;have reg:=value L s z tags base safe p g i
    cases h:bit i
    · simpa only [h,Bool.false_eq_true,if_false,sub_eq_add_neg] using plus (constant (I:=I) (1:R)) (neg reg)
    · exact reg
  · intro i v
    have weight_: (2:R)^(v.2.val+1)∣targetCoeff L s live t z p g i v:=
      real_weight L live t z p g i v.1.val v.2.val (address_cross L s printed live t (PermissionUniversalRight.active live) p g i v.1.val v.1.property.1)
    have div_:(2:R)∣targetCoeff L s live t z p g i v:=(dvd_pow_self _ (Nat.succ_ne_zero _)).trans weight_
    cases h:bit i
    · exact dvd_neg.mpr div_
    · exact div_
  · intro v;exact measure L tags base p _ v.1.val v.2.val
end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.regular_slots
