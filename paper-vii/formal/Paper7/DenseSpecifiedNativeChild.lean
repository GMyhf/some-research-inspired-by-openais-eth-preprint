import Paper7.DenseSpecifiedInherited
import Paper7.DenseSpecifiedPacketSum

/-! The target of the address is the original selected recurrence child.
The bijection is its own physical bit view. Its new tables are the
coefficient entries created at the parent and its retained tables are
the unchanged original numerical tables. -/
noncomputable section
namespace Paper7.DenseChild
open NativeNetwork NativeDfsActive NativeDfsNetwork NativeDfsNetwork.PortWords NativeDfsLeaf.RingFiles
open NativeTiles NativePackets SelectedRows
open scoped BigOperators
set_option maxHeartbeats 750000
variable {z:Address} (c:Charts z)

def Charts.nativeNet : Net z.W:=SelectedRecurrence.childNet z.ticket.S z.g.d.isLt z.g.at_.point.val
  z.ticket.arg.arg c.F c.O z.ticket.beta z.g.g

theorem Charts.inherited_value (left_:c.left.promised) (right_:c.right.promised) (X:Fin z.g.geometry.E→Bool):
    z.ν (inherited c.O.tiles (retainedRow c.F c.O) (retainedCol c.F c.O) z.g.g (c.θ X))=
      ∏j,Packet.unary_ z j (X j):=by
  unfold inherited
  rw [map_mul,c.left_value left_,c.right_value right_]
  let f:=fun j=>Packet.unary_ z j (X j)
  apply Eq.trans _ ((halfIndex z).prod_comp f)
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro i _
    change _=Sum.elim _ _ ((halfIndex z).symm (halfIndex z (.inl i)))
    rw [Equiv.symm_apply_apply];rfl
  · apply Finset.prod_congr rfl;intro i _
    change _=Sum.elim _ _ ((halfIndex z).symm (halfIndex z (.inr i)))
    rw [Equiv.symm_apply_apply];rfl

def Charts.packetEntry (X:Bits c.O.tiles z.g.g) (k:Fin z.ticket.names):z.W:=
  SelectedPacket.entry c.O.tiles z.ticket.S z.g.d.isLt z.g.at_.point.val (show z.W from z.ticket.arg.arg)
    z.ticket.beta k z.g.g (packetBits c.O.tiles z.g.g X k)
def Charts.rawTerm (X:Bits c.O.tiles z.g.g):z.W:=
  inherited c.O.tiles (retainedRow c.F c.O) (retainedCol c.F c.O) z.g.g X*∏k,c.packetEntry X k

theorem Charts.entry_at (k:Fin z.ticket.names) (X:Fin z.g.geometry.E→Bool):
    Packet.pTable z k (word (Packet.birth ⟨z,k⟩).own k X)=z.ν (c.packetEntry (c.θ X) k):=by
  let b:Birth:=⟨z.ticket,k⟩
  apply congrArg z.ν
  exact congrArg (SelectedPacket.entry c.O.tiles z.ticket.S z.g.d.isLt z.g.at_.point.val (show z.W from z.ticket.arg.arg)
    z.ticket.beta k z.g.g) (Placed.stored_pins b c.leftTable c.rightTable X)

theorem Charts.net_sum:contraction c.nativeNet=∑X,c.rawTerm X:=
  SelectedRecurrence.child_value z.ticket.S z.g.d.isLt z.g.at_.point.val (show z.W from z.ticket.arg.arg)
    c.F c.O z.ticket.beta z.g.g

theorem Charts.original (left_:c.left.promised) (right_:c.right.promised):
    (∏k:Fin z.ticket.names,(Packet.calculation ⟨z,k⟩).all_)=z.ν (contraction c.nativeNet):=by
  rw [Packet.global,c.net_sum]
  have distribute:z.ν (∑X,c.rawTerm X)=∑X,z.ν (c.rawTerm X):=map_sum z.ν.toRingHom _ _
  rw [distribute]
  apply Eq.trans _ (c.θ.sum_comp (fun X=>z.ν (c.rawTerm X)))
  apply Finset.sum_congr (by ext;simp);intro X _
  unfold rawTerm
  rw [map_mul,c.inherited_value left_ right_,map_prod]
  apply congrArg₂ (·*·) rfl
  exact Finset.prod_congr (by ext;simp) (fun k _=>c.entry_at k X)

end Paper7.DenseChild
#print axioms Paper7.DenseChild.Charts.original
