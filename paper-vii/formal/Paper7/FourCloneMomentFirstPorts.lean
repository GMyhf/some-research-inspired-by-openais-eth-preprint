import Paper7.FourCloneMomentRows
import Paper7.FourCloneMomentRouting

/-! A true source row outside the first physical slot cannot see a
real partial shift at the last outer node. This holds for the native
child bit assignment at its retained owner and every original wire. -/
noncomputable section
namespace Paper7.FourCloneMoment.Routing
open FinitePrecision NativePackets NativeTiles NativeNetwork SelectedRows ModeLabels MenuRows ZeroMode
open scoped BigOperators
variable {R:Type} [CommRing R] {N:Net R} {a B d r:ℕ} (F:Packing N a B) (O:Ownership F d r)
def first (e:N.E):Prop:=let w:=F.rowWire.symm e;(F.P.rowSlot w.1 w.2).val=0
def last_ (e:N.E):Prop:=let w:=F.colWire.symm e;(F.P.colSlot w.1 w.2).val=2^a-1
def separate:Prop:=∀e f:N.E,first F e→first F f→N.left e=N.left f→e=f

omit [CommRing R] in
theorem ends (p:Fin B) (i:Fin (F.P.rows p)) (j:Fin (F.P.cols p))
    (hit:NativeCauchy.node (origin a) (Kernel.last a)=(F.P.colSlot p j).val-(F.P.rowSlot p i).val):
    (F.P.rowSlot p i).val=0 ∧ (F.P.colSlot p j).val=2^a-1:=by
  have node:NativeCauchy.node (origin a) (Kernel.last a)=((2^a:ℕ):ℤ)-1:=PermissionUniversalRight.node_right
  rw [node] at hit
  have l:=(F.P.rowSlot p i).isLt;have h:=(F.P.colSlot p j).isLt;have hp:=Nat.two_pow_pos a;omega
omit [CommRing R] in
theorem missing {e:N.E} (miss:¬first F e) (g:Fin r) (belongs:O.rg (N.left e)=g) (x:ColBits O.tiles g):
    rowEmbed F O g (route O.tiles (Kernel.last a) g x) e=false:=by
  obtain ⟨p,k,i,rfl⟩:=row_rep F O e
  have same:k=g:=(O.row_in p k i).symm.trans belongs
  subst k
  rw [row_physical]
  apply shifted_missing;intro j hit
  apply miss
  unfold first;rw [Equiv.symm_apply_apply]
  exact (ends F p _ _ hit).1
end Paper7.FourCloneMoment.Routing
#print axioms Paper7.FourCloneMoment.Routing.missing
