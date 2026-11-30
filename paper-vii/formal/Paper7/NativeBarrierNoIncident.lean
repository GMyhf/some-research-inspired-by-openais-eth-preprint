import Paper7.FinitePrecisionZeroMode

namespace Paper7.NativeBarrierMode
open FinitePrecision NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a B d r n:ℕ} {R:Type} [CommRing R] {G:Layout a B} (L:TileMap G d r)
variable (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R)

theorem no_incident_packet (β:Address s d n) (p:Fin B) (g:Fin r) (x:PBits L p g)
    (incoming:β p g=0) (outgoing:∀h (v:Target s p h d n),src s p v.1.val=g → (β p h) v=0):
    entry L s small t z β p g x=entry L s small t z (ZeroMode.empty s d n) p g x:=by
  have powers:sourcePowers L (R:=R) s β p g x=1:=by
    unfold sourcePowers
    apply prod_eq_one
    intro h _
    apply prod_eq_one
    intro v _
    by_cases hit:src s p v.1.val=g
    · rw [if_pos hit,outgoing h v hit,pow_zero]
    · rw [if_neg hit]
  rw [entry,entry,powers,incoming]
  simp only [ZeroMode.empty,sourcePowers,Finsupp.coe_zero,Pi.zero_apply,
    pow_zero,ite_self,prod_const_one,mul_one]

variable {N:Net R} (F:Packing N a B) (O:Ownership F d r)
theorem no_incident_child (β:Address s d n) (g:Fin r)
    (incoming:∀p,β p g=0) (outgoing:∀p h (v:Target s p h d n),src s p v.1.val=g → (β p h) v=0):
    contraction (SelectedRecurrence.childNet s small t z F O β g)=
      contraction (SelectedRecurrence.childNet s small t z F O (ZeroMode.empty s d n) g):=by
  simp only [SelectedRecurrence.child_value,value]
  apply sum_congr rfl
  intro x _
  congr 1
  apply prod_congr rfl
  intro p _
  exact no_incident_packet (O).tiles s small t z β p g _ (incoming p) (outgoing p)

end Paper7.NativeBarrierMode
#print axioms Paper7.NativeBarrierMode.no_incident_child
