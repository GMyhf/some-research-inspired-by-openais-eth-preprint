import Paper7.NativeGraphPacketDensity
import Paper7.AlgebraSourceCap

/-! Read one symbol of an ordered packet class and keep the complementary
coordinates. Real ports in this fiber inject into its actual padded seats,
with the exact 1/64 factor on both sides. -/
namespace Paper7.NativePhysicalSlots.Packing
open SourceSeats
variable {a E:ℕ}

abbrev residual (d:Fin a):=Rest d 64×Label a
def splitClass (right:Bool) (d:Fin a):Class a≃Fin 64×residual d:=
  ((direction right a 64).trans (Equiv.prodCongr (Equiv.funSplitAt d (Fin 64)) (Equiv.refl _))).trans (Equiv.prodAssoc ..)

theorem first (right:Bool) (d:Fin a) (c:Class a):((splitClass right d) c).1=(if right then c.2 else c.1) d:=by
  cases right <;>rfl

def inClass (tag:Fin E→Class a) (e:Fin E):Class a×Fin (copies tag*2^a):=
  (tag e,⟨(rank tag e).val,(rank tag e).isLt.trans_le (fits ..)⟩)

theorem inClass_injective (tag:Fin E→Class a):Function.Injective (inClass tag):=by
  intro i j equal
  have ec:tag i=tag j:=congrArg Prod.fst equal
  have er:(rank tag i).val=(rank tag j).val:=congrArg (fun x:Class a×Fin (copies tag*2^a)=>x.2.val) equal
  have mem:classMask tag (tag j) i=true:=by simp [classMask,ec]
  have ord:(ordinal (classMask tag (tag j)) i mem).val=(rank tag i).val:=by
    change (slots (classMask tag (tag j))).idxOf i=(slots (classMask tag (tag i))).idxOf i;rw [ec]
  exact (occupied_ordinal _ i mem).symm.trans ((congrArg (physical (classMask tag (tag j))) (Fin.ext (ord.trans er))).trans (rank_at tag j))

abbrev lane (tag:Fin E→Class a) (right:Bool) (d:Fin a) (g:Fin 64):=
  {i:Fin E//(if right then (tag i).2 else (tag i).1) d=g}

def store (tag:Fin E→Class a) (right:Bool) (d:Fin a) (g:Fin 64) (i:lane tag right d g):residual d×Fin (copies tag*2^a):=
  (((splitClass right d) (tag i.val)).2,(inClass tag i.val).2)

theorem store_injective (tag:Fin E→Class a) (side:Bool) (d:Fin a) (g:Fin 64):Function.Injective (store tag side d g):=by
  intro i j eq
  have tagEq:tag i.val=tag j.val:=by
    apply (splitClass side d).injective
    exact Prod.ext (by rw [first,first];exact i.property.trans j.property.symm) (congrArg Prod.fst eq)
  have rr:(inClass tag i.val).2=(inClass tag j.val).2:=congrArg (fun z:residual d×Fin (copies tag*2^a)=>z.2) eq
  exact Subtype.ext ((inClass_injective tag) (Prod.ext tagEq rr))

theorem group_size (tag:Fin E→Class a) (side:Bool) (d:Fin a) (g:Fin 64):
    64*Fintype.card (lane tag side d g)≤packets tag*2^a:=by
  let s:=Fintype.card (residual d)
  have size_:64*s=classes a:=by
    have eq:=Fintype.card_congr (splitClass side d)
    calc 64*s=Fintype.card (Fin 64×residual d):=by rw [Fintype.card_prod,Fintype.card_fin]
         _=Fintype.card (Class a):=eq.symm
         _=classes a:=(Fintype.card_congr (number a)).trans (Fintype.card_fin _)
  have bound_:=Fintype.card_le_of_injective _ (store_injective tag side d g)
  rw [Fintype.card_prod,Fintype.card_fin] at bound_
  calc 64*Fintype.card (lane tag side d g)≤64*(s*(copies tag*2^a)):=Nat.mul_le_mul_left _ bound_
       _=(64*s)*copies tag*2^a:=by ring
       _=_:=by rw [size_];rfl
end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.group_size
