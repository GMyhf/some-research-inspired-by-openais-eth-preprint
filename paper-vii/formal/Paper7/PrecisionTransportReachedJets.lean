import Paper7.PrecisionTransportReachedChildren
import Paper7.PrecisionTransportReciprocal

/-! After the physical Lagrange computation, the original truncated
quotient jet is the convolution with the very public reciprocal whose
signed tape fields were calculated from this mesh. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Reciprocal
open NativeMesh NativeChart TruncatedProbeMenu Polynomial Finset
open scoped Polynomial BigOperators Classical
theorem jet_coeff {R:Type} [CommRing R] {a u M:ℕ} (κ:Base→+*R) (t:Points a u)
    (data:Fin (count (height M u) t)→R) (r:Fin (count (height M u) t)):
    (jets κ t data).coeff r.val=∑j,data j*(if j.val≤r.val then κ (scalar t (height M u) (r.val-j.val)) else 0):=by
  rw [jets_expand,finset_sum_coeff]
  apply sum_congr rfl;intro j _
  rw [coeff_smul,smul_eq_mul,coeff_map,piece_coeff _ _ _ _ r.isLt]
  split <;>simp only [map_zero]
end Paper7.NativeRow.PublicFile.Reciprocal
namespace Paper7.NativeRow.PublicFile.Original.WideProbe
open NativeDfsActive NativeDfsActive.History NativeMesh NativePackets NativeShadow NativeProbes NativeOrder
  PermissionModulusSchedule Polynomial Finset
open scoped Polynomial BigOperators Classical
attribute [local irreducible] PermissionModulusLift.lifted budget
theorem mapped_sum {R S I:Type} [CommRing R] [CommRing S] [Fintype I] (φ:R→+*S) (x:I→R):φ (∑i,x i)=∑i,φ (x i):=map_sum φ _ _
theorem reached_height (z:Calls):height (wires z.b.F.P) z.b.z.u=h z.b.s.E z.b.z.u:=by
  rw [Placed.wire_number z.b.s z.b.L z.b.H]
theorem original_jet (z:Calls) (r:Fin (count (height (wires z.b.F.P) z.b.z.u) z.t)):
    z.φ (z.b.frozen.jetWords z.b.numeric (z.b.z.p-1) z.parent z.kids ⟨z.t,r⟩)=
      ∑j:Fin (count (height (wires z.b.F.P) z.b.z.u) z.t),z.result.coeff j.val*
        (if j.val≤r.val then z.φ (NativeWords.reduce z.b.ring z.W (z.b.numeric.coeff
          (z.b.numeric.base (Reciprocal.scalar z.t (h z.b.s.E z.b.z.u) (r.val-j.val))))) else 0):=by
  let x:=z.b.frozen.localWords z.b.numeric (z.b.z.p-1) z.parent z.kids z.t
  let κ:TruncatedProbeMenu.Base→+*NativeWords.Word z.b.ring z.W:=
    (NativeWords.reduce z.b.ring z.W).comp (z.b.numeric.coeff.comp z.b.numeric.base)
  change z.φ ((jets κ z.t x).coeff r.val)=_
  rw [Reciprocal.jet_coeff,mapped_sum z.φ]
  apply sum_congr rfl;intro j _
  rw [map_mul,show z.φ (x j)=z.result.coeff j.val from original_coefficient z j]
  apply congrArg (z.result.coeff j.val*·)
  split
  · exact congrArg (fun H=>z.φ (κ (Reciprocal.scalar z.t H (r.val-j.val)))) (reached_height z)
  · exact map_zero _
end Paper7.NativeRow.PublicFile.Original.WideProbe
#print axioms Paper7.NativeRow.PublicFile.Original.WideProbe.original_jet
