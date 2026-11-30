import Paper7.NativeMersenneAggregationRun
import Paper7.NativeWordJetCoordinates
import Paper7.AlgebraNativeScalarWord
import Paper7.NativeMersenneSameSource

/-! The returned constant coordinate, in the actual iterated quotient,
is the ordinary word representing the sum of the same root addresses. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy NativePackets PermissionJetRingRegisters NativeWordJet
  PermissionCompanionPolynomial NativeOrder NativeFinite TruncatedProbeMenu Polynomial
open scoped Polynomial BigOperators

def mapped (f:Base[X]) (w ell:ℕ):Base→+*AlgebraWord f w ell:=
  (equiv (AdjoinRoot f) w ell).toRingHom.comp ((NativeWords.reduce (Coeff f ell) w).comp (algebraMap Base (Coeff f ell)))

theorem first_base (f:Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (w ell:ℕ) (pos:0<ell) (z:Base):
    array f hm degree (mapped f w ell z) 0 0=reduce w z:=by
  let row:Fin ell:=⟨0,pos⟩;let col:Fin (n+1):=0
  have first:=component f hm degree (mapped f w ell z) row col
  change array f hm degree _ row col=_
  rw [first,mapped,RingHom.comp_apply,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,original_coordinate]
  change coord (twoBasis hm (by omega) ell) w (NativeWords.reduce _ w _) _=_
  rw [coord_reduce]
  have scalar:(algebraMap Base (Coeff f ell)) z=z • (twoBasis hm (by omega) ell) ((finCongr degree).symm col,row):=by
    have basis':(twoBasis hm (by omega) ell) ((finCongr degree).symm col,row)=1:=basis_zero hm (by omega) pos
    rw [basis'];simp [Algebra.smul_def]
  rw [scalar,map_smul,Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

attribute [local instance] Scale.tableType

theorem source_scalar (s p:ℕ) (f:Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ell:ℕ) (pos:0<ell):
    let a:=Scale.a s;let j:=Scale.j s;let P:=Scale.chosen s;let w:=Scale.width s p
    let A:=AlgebraWord f w ell
    array f hm degree (total A j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a)) 0 0=
      ∑β:Scale.typedTable s,Scale.sourceValue s p β:=by
  let a:=Scale.a s;let j:=Scale.j s;let P:=Scale.chosen s;let w:=Scale.width s p
  have cross_ (p':Fin P) (i:Fin (2^j-1)):Odd (gap (rootPoint a) (evenBank P j a p' i)):=by
    refine ⟨i.val,even_row a i.val (Scale.pos_a s) ?_⟩
    have h:Scale.k s≤2^a/2:=Scale.side_room s
    have hi:i.val<Scale.k s:=i.isLt;omega
  dsimp only;rw [(Scale.original_table s p).2.2.2.2.2.1,←map_total (mapped f w ell) _ _ _ _ _ cross_,
    first_base f hm degree w ell pos, map_total (reduce w) _ _ _ _ _ cross_]

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.source_scalar
