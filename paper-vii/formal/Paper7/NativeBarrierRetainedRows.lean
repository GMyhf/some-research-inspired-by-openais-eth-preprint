import Paper7.NativeBarrierStar
import Paper7.AlgebraNativeChild

namespace Paper7.NativeBarrier
open NativeNetwork NativePackets NativeTiles
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)
variable {a B d r:ℕ} (F:Packing (star T row pin) a B) (O:Ownership F d r)

def rowAddress (g:Fin r) (u:ChildRows F O g):{e:I⊕J//O.rg e=g}:=
  ⟨F.rowWire ⟨u.1,O.tiles.rowAt u.1 ⟨g,u.2⟩⟩,O.row_in ..⟩

theorem rowAddress_bijective (g:Fin r):Function.Bijective (rowAddress T row pin F O g):=by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have address:=F.rowWire.injective (congrArg Subtype.val eq)
    have pk:=congrArg Sigma.fst address
    change p=q at pk
    subst q
    have slot:O.tiles.rowAt p ⟨g,i⟩=O.tiles.rowAt p ⟨g,j⟩:=eq_of_heq (Sigma.mk.inj_iff.mp address).2
    exact congrArg (Sigma.mk p) (eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.rowAt p).injective slot)).2)
  · rintro ⟨e,own⟩
    obtain ⟨p,h,i,rfl⟩:=row_rep F O e
    have eq:h=g:=(O.row_in p h i).symm.trans own
    subst h
    exact ⟨⟨p,i⟩,rfl⟩

noncomputable def unaryRow (g:Fin r) (p:Fin B) (i:Fin (O.tiles.rows p g)) (bit:Bool):R:=
  row (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩) bit

theorem retained_unary (g:Fin r) (y:RowBits O.tiles g):
    retainedRow F O g y=∏p,∏i,unaryRow T row pin F O g p i (y p i):=by
  unfold retainedRow
  have change_index:(∏v:{e:I⊕J//O.rg e=g},row v.val (rowEmbed F O g y v.val))=
      ∏u:ChildRows F O g,row (rowAddress T row pin F O g u).val
        (rowEmbed F O g y (rowAddress T row pin F O g u).val):=by
    symm
    apply Fintype.prod_equiv (Equiv.ofBijective _ (rowAddress_bijective T row pin F O g))
    intro u
    rfl
  change (∏v:{e:I⊕J//O.rg e=g},row v.val (rowEmbed F O g y v.val))=_
  rw [change_index,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro i _
  change row (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩)
    (rowEmbed F O g y (F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩))=_
  rw [row_physical]
  rfl

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.retained_unary
