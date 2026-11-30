import Paper7.NativeBarrierHost

namespace Paper7.NativeBarrier
open NativeNetwork
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)

theorem left_degree (v:(star T row pin).V):Fintype.card {e:(star T row pin).E//(star T row pin).left e=v}=1:=by
  letI:Unique {e:(star T row pin).E//(star T row pin).left e=v}:=
    ⟨⟨⟨v,rfl⟩⟩,fun z=>Subtype.ext z.property⟩
  exact Fintype.card_unique

def mainPorts:{e:(star T row pin).E//(star T row pin).right e=.inl ()}≃I where
  toFun z:=match z with
    | ⟨.inl i,_⟩=>i
    | ⟨.inr _,he⟩=>nomatch he
  invFun i:=⟨.inl i,rfl⟩
  left_inv:=by rintro ⟨e,he⟩;cases e with
    | inl _=>rfl
    | inr _=>cases he
  right_inv _:=rfl

theorem main_degree:Fintype.card {e:(star T row pin).E//(star T row pin).right e=.inl ()}=Fintype.card I:=
  Fintype.card_congr (mainPorts T row pin)

theorem pin_degree (j:J):Fintype.card {e:(star T row pin).E//(star T row pin).right e=.inr j}=1:=by
  letI:Unique {e:(star T row pin).E//(star T row pin).right e=.inr j}:=
    ⟨⟨⟨.inr j,rfl⟩⟩,by
      rintro ⟨e,he⟩
      apply Subtype.ext
      cases e with
      | inl _=>cases he
      | inr k=>exact congrArg Sum.inr (Sum.inr.inj he)⟩
  exact Fintype.card_unique

theorem vertex_bound:Fintype.card (star T row pin).V+Fintype.card (star T row pin).W≤
    2*Fintype.card (star T row pin).E+1:=by
  change Fintype.card (I⊕J)+Fintype.card (Unit⊕J)≤2*Fintype.card (I⊕J)+1
  simp only [Fintype.card_sum,Fintype.card_unit]
  omega

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.main_degree
#print axioms Paper7.NativeBarrier.pin_degree
