import Paper7.DenseSpecifiedOriginalSide
import Paper7.DenseSpecifiedRequest

/-! Retained vertices in the selected physical child consume precisely their
old incident spins. Pairing each scalar with its port zero turns their native
product into the displayed product on numbered retained half edges. -/
noncomputable section
namespace Paper7.DenseChild
open NativeNetwork NativeDfsActive NativeDfsNetwork NativeDfsLeaf.RingFiles DenseCreation
open NativeTiles NativePackets
open scoped BigOperators
set_option maxHeartbeats 650000

variable (z:Address)
abbrev Address.Coeff := NativeOrder.Coeff (PermissionModulusLift.lifted z.S) 1
abbrev Address.W := NativeWords.Word z.Coeff z.w
abbrev Address.ν := NativeWordJet.equiv (AdjoinRoot (PermissionModulusLift.lifted z.S)) z.w 1
structure Charts where
  left : SideChart z.L z.g.s.x
  right : SideChart z.R z.g.s.y
def Charts.ofShape (lv:z.L.side.vertices=z.g.s.V) (rv:z.R.side.vertices=z.g.s.H) : Charts z :=
  ⟨⟨lv,z.root.alignL⟩,⟨rv,z.root.alignR⟩⟩
variable {z} (c:Charts z)
def Charts.leftTable:Placed.Left z.g.s z.W:=fun v X=>(c.left.table v X).val
def Charts.rightTable:Placed.Right z.g.s z.W:=fun v X=>(c.right.table v X).val
abbrev Charts.F:=Placed.pack z.g.s c.leftTable c.rightTable
abbrev Charts.O:=Placed.owns z.g.s c.leftTable c.rightTable z.g.d
abbrev Charts.θ:(Fin z.g.geometry.E→Bool)≃Bits c.O.tiles z.g.g:=
  (((Placed.names z.g c.leftTable c.rightTable).symm).arrowCongr (Equiv.refl Bool)).trans (bitView c.F c.O z.g.g)
abbrev halfIndex (z:Address):=halfNumber z.g.s.x z.g.s.y z.g.r z.g.c z.g.g
def Charts.leftBit (X:Fin z.g.geometry.E→Bool) (e:{i:Fin z.m//z.g.r (z.g.s.x i)=z.g.g}):Element z.S z.w 1:=
  (z.L.weighed z.w e.val (X (halfIndex z (.inl e))):Element z.S z.w 1)
def Charts.rightBit (X:Fin z.g.geometry.E→Bool) (e:{i:Fin z.m//z.g.c (z.g.s.y i)=z.g.g}):Element z.S z.w 1:=
  (z.R.weighed z.w e.val (X (halfIndex z (.inr e))):Element z.S z.w 1)

theorem Charts.left_value (good:c.left.promised) (X:Fin z.g.geometry.E→Bool):
    z.ν (retainedRow c.F c.O z.g.g (c.θ X).1)=∏e,leftBit (z:=z) X e:=by
  let σ:=rowEmbed c.F c.O z.g.g (c.θ X).1
  unfold retainedRow
  rw [map_prod]
  apply Eq.trans _ ((flattenPort z.g.s.x z.g.r z.g.g).prod_comp (leftBit (z:=z) X))
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr (by ext;simp);intro v _
  change z.ν (((c.left.table v.val (fun e=>σ e.val)).val:z.W))=_
  rw [map_natCast,c.left.local_value z.S z.w good]
  apply Finset.prod_congr (by ext;simp);intro e _
  apply congrArg (fun bit=>(z.L.weighed z.w e.val bit:Element z.S z.w 1))
  exact Placed.inherited_row z.g c.leftTable c.rightTable X e.val ((congrArg z.g.r e.property).trans v.property)

theorem Charts.right_value (good:c.right.promised) (X:Fin z.g.geometry.E→Bool):
    z.ν (retainedCol c.F c.O z.g.g (c.θ X).2)=∏e,rightBit (z:=z) X e:=by
  let σ:=colEmbed c.F c.O z.g.g (c.θ X).2
  unfold retainedCol
  rw [map_prod]
  apply Eq.trans _ ((flattenPort z.g.s.y z.g.c z.g.g).prod_comp (rightBit (z:=z) X))
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr (by ext;simp);intro v _
  change z.ν (((c.right.table v.val (fun e=>σ e.val)).val:z.W))=_
  rw [map_natCast,c.right.local_value z.S z.w good]
  apply Finset.prod_congr (by ext;simp);intro e _
  apply congrArg (fun bit=>(z.R.weighed z.w e.val bit:Element z.S z.w 1))
  exact Placed.inherited_col z.g c.leftTable c.rightTable X e.val ((congrArg z.g.c e.property).trans v.property)

end Paper7.DenseChild
#print axioms Paper7.DenseChild.Charts.left_value
#print axioms Paper7.DenseChild.Charts.right_value
