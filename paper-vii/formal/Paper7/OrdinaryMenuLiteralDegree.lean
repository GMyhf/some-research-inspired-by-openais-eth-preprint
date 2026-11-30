import Paper7.OrdinaryMenuLiteralGraph
import Paper7.AlgebraPermissionUniversalAugmentedDegree
import Paper7.NativePhysicalSlots

/-! The literal formula supplies its original degree bound. The two
ends of a subdividing wire are counted separately. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open SourceSeats SourceFormula CNFCloning SourceHost SourceFilling NativePhysicalSlots NativeNetwork
open scoped Classical
namespace Fibres
variable {A B C D:Type}
def inl (f:A→B)(g:C→D)(v:B):{e:A⊕C//Sum.map f g e=.inl v}≃{e:A//f e=v} where
  toFun:=by
    rintro ⟨e,h⟩
    cases e with
    | inl x=>exact ⟨x,Sum.inl.inj h⟩
    | inr x=>exact False.elim (Sum.inr_ne_inl h)
  invFun z:=⟨.inl z.val,congrArg Sum.inl z.property⟩
  left_inv:=by rintro ⟨e|e,h⟩;rfl;contradiction
  right_inv:=fun _=>rfl
def inr (f:A→B)(g:C→D)(v:D):{e:A⊕C//Sum.map f g e=.inr v}≃{e:C//g e=v} where
  toFun:=by
    rintro ⟨e,h⟩
    cases e with
    | inr x=>exact ⟨x,Sum.inr.inj h⟩
    | inl x=>exact False.elim (Sum.inl_ne_inr h)
  invFun z:=⟨.inr z.val,congrArg Sum.inr z.property⟩
  left_inv:=by rintro ⟨e|e,h⟩;contradiction;rfl
  right_inv:=fun _=>rfl
def unique(v:A):{e:A//id e=v}≃Unit where
  toFun _:=()
  invFun _:=⟨v,rfl⟩
  left_inv e:=Subtype.ext e.property.symm
  right_inv _:=rfl
def pair(v:A):{e:A×Bool//e.1=v}≃Bool where
  toFun e:=e.val.2
  invFun b:=⟨(v,b),rfl⟩
  left_inv:=by rintro ⟨⟨x,b⟩,h⟩;cases h;rfl
  right_inv _:=rfl
def catalog (f:Fin m→Bool):Fin (slots f).length≃{i:Fin m//f i=true} where
  toFun j:=⟨NativePhysicalSlots.physical f j,occupied f j⟩
  invFun i:=ordinal f i.val i.property
  left_inv:=ordinal_occupied f
  right_inv i:=Subtype.ext (occupied_ordinal f i i.property)
end Fibres

abbrev oldRows(p:Formula)(v:Nodes p.F) := {e:Position p.F×Bool//sideOwner p.F e=v}
theorem original_degree(p:Formula)(δ:ℕ)(three:3≤δ)(small:∀j,Fintype.card (Fiber p.F j)≤δ)(v:Nodes p.F):
    Fintype.card (oldRows p v)≤δ:=by
  rcases v with x|c
  · exact (Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide p.F x)).symm.trans_le (small x)
  · rw [show Fintype.card (oldRows p (.inr c))=p.F[c].length from
      (Fintype.card_congr (PermissionUniversalAugmentedDegree.clauseSide p.F c)).symm.trans (Fintype.card_fin _)]
    exact (p.three _ (List.getElem_mem ..)).trans three
theorem input_degrees(p:Formula)(δ:ℕ)(three:3≤δ)(small:∀j,Fintype.card (Fiber p.F j)≤δ):
    (∀j,Fintype.card {i:Fin (M0 p)//left p i=j}≤δ) ∧
    (∀j,Fintype.card {i:Fin (M0 p)//right p i=j}=2):=by
  constructor
  · intro v
    let x:=finSumFinEquiv.symm v
    let e: {i:Fin (M0 p)//left p i=v}≃ oldRows p x:=(wire p).subtypeEquiv (fun i=>finSumFinEquiv.apply_eq_iff_eq_symm_apply)
    exact (Fintype.card_congr e).trans_le (original_degree p δ three small x)
  · intro v
    let e:{i:Fin (M0 p)//right p i=v}≃{z:Position p.F×Bool//z.1=(places p).name v}:=
      (wire p).subtypeEquiv (fun i=>(places p).name.symm.apply_eq_iff_eq_symm_apply)
    exact (Fintype.card_congr (e.trans (Fibres.pair _))).trans Fintype.card_bool

end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.original_degree
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.input_degrees
