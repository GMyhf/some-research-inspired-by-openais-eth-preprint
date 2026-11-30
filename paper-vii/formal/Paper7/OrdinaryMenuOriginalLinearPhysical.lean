import Paper7.OrdinaryMenuOriginalLinearSemantics
import Paper7.OrdinaryMenuPhysicalAddressFields
import Paper7.OrdinaryMenuSignedPhysicalGrid

/-! The total signed high-bit language has one public physical meaning throughout the full size range. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

def SignedAt (T:Files.Word→Bool) (w:Files.Word) (l:Layout):Prop:=
  ∀(t:(signedShape l).Node)(k:Fin ((signedShape l).many t))(c:Fin (degree l.variables_))
    (i:Fin ((signedShape l).width t)),(l.M / 16) ≤ i.val →
    T (address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val))=
      Payload.digit (Payload.signed l t.val) (PhysicalDigits.probe (signedShape l) t k (signed_room l t)) 0 c.val i.val

theorem signed_large {δ:ℕ} (three:3≤δ) (T:Files.Word→Bool) (w:Files.Word) (j:RootJob δ)
    (read:∀(t:(j.grid three).z.points)(k:Fin ((j.grid three).count t)) (c:Fin (degree j.l.scale))
      (i:Fin ((j.grid three).w t)),(j.l.M / 16) ≤ i.val →
      T (address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val))=Explicit.Linear.Original.numerical three j t k c i):
    SignedAt T w j.l:=by
  intro t k c i high
  let q:=SignedGrid.ticket three j t k
  let a:=Fin.cast (j.l.actual_degree δ j.cut).symm c
  let b:=Fin.cast (SignedGrid.clock three j t).symm i
  let g:=j.grid three
  have pointName:q.1.val.val=t.val.val:=SignedGrid.listed three j t
  have probeName:q.2.val=k.val:=SignedGrid.ticket_index three j t k
  have coeffName:a.val=c.val:=Fin.coe_cast (j.l.actual_degree δ j.cut).symm c
  have bitName:b.val=i.val:=Fin.coe_cast (SignedGrid.clock three j t).symm i
  have name:=AddressFields.request T w pointName probeName coeffName bitName
  have paid:j.l.M/16≤b.val:=high.trans_eq bitName.symm
  let field:=fun u v:ℕ=>(PermissionJetRingRegisters.array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 u).val.testBit v
  have ordinate:Explicit.Linear.Original.numerical three j q.1 q.2 a b=field c.val i.val:=
    AddressFields.read_cast field (j.l.actual_degree δ j.cut).symm (SignedGrid.clock three j t).symm c i
  exact name.symm.trans ((read q.1 q.2 a b paid).trans (ordinate.trans (SignedGrid.source_bit three j t k c i)))

theorem signed_language {δ:ℕ} (three:3≤δ) (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,DigitClass T ∧ ∀(l:Layout), (∀v,Fintype.card (Fiber l.p.F v)≤δ)→
      ∀(w tail:Files.Word),PermissionIndexedFile.parse w=some (⟨l.p.n,l.p.F⟩,tail)→
        l.p.n≤C*(w.length+1)^e→SignedAt T w l:=by
  obtain ⟨T,small,large,power⟩:=Explicit.Linear.Original.actual_language three C e co exp
  refine ⟨T,power,?_⟩
  intro l occ w tail valid names
  by_cases below:lam l.p<minimum δ
  · exact small l occ below w tail valid
  · let j:RootJob δ:=⟨l,occ,Nat.le_of_not_gt below⟩
    exact signed_large three T w j (large j w tail valid names)

#print axioms signed_language
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
