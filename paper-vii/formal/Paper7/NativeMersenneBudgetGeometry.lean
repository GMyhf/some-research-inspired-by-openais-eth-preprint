import Paper7.NativeMersenneCECrossings
import Paper7.NativeMersenneBudgetAddresses

/-! Every padded ordered-pair template, for every graph and every
positive label dimension, has the same exact zero-coordinate crossing
fraction. Empty slots change no part of this counting identity. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open NativePhysicalSlots.Packing ModeLabels
open scoped BigOperators

def labelAt (tag:Fin M→Class a) (d:Fin a):Symbols (packets tag) 64:=NativePhysicalSlots.symbols (labels tag) d

def headMap (tag:Fin M→Class a) (d:Fin a):Fin (packets tag)≃Scale.PairHead×GraphFirst.TailAt d (copies tag):=
  (GraphFirst.namedPacket tag).trans (GraphFirst.headsAt d _)

def crossingMap (tag:Fin M→Class a) (d:Fin a):
    Picked (labelAt tag d)≃{b:Scale.PairHead//b.1≠b.2}×GraphFirst.TailAt d (copies tag) where
  toFun p:=(⟨(headMap tag d p.val).1,p.property⟩,(headMap tag d p.val).2)
  invFun z:=⟨(headMap tag d).symm (z.1.val,z.2),by
    change ((headMap tag d ((headMap tag d).symm _)).1.1≠(headMap tag d ((headMap tag d).symm _)).1.2)
    rw [Equiv.apply_symm_apply];exact z.1.property⟩
  left_inv p:=Subtype.ext ((headMap tag d).symm_apply_apply p.val)
  right_inv z:=by simp only [Equiv.apply_symm_apply]

theorem geometry (tag:Fin M→Class a) (d:Fin a):
    64*Fintype.card (Picked (labelAt tag d))=63*packets tag ∧ M≤packets tag*2^a:=by
  let H:=Fintype.card (GraphFirst.TailAt d (copies tag))
  have N:packets tag=(64*64)*H:=by
    have e:=(Fintype.card_fin _).symm.trans (Fintype.card_congr (headMap tag d))
    exact e.trans (by rw [Fintype.card_prod];change Fintype.card (Fin 64×Fin 64)*H=_;rw [Fintype.card_prod,Fintype.card_fin])
  have Q:Fintype.card (Picked (labelAt tag d))=(64*63)*H:=
    (Fintype.card_congr (crossingMap tag d)).trans (by rw [Fintype.card_prod,Scale.head_count])
  constructor
  · rw [Q,N];ring
  · simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_le_of_injective _ (unique tag)

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.geometry
