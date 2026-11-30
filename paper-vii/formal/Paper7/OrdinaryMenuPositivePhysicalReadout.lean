import Paper7.OrdinaryMenuPositiveNamedQueries
import Paper7.OrdinaryMenuPhysicalAddressFields
import Paper7.OrdinaryMenuPositivePhysicalGrid

/-! A single counting query reads every positive-only active physical layout throughout the full original size range. The table and machine use the same four original address fields. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
open NativeDfsControl NativeDfsControl.Files CNFCloning PermissionModulusSchedule
open Explicit FiniteRoot FiniteRoot.PhysicalDigits Layout Boundary.Literal

def PositiveAt (T:Files.Word→Bool) (w:Files.Word) (n:Physical):Prop:=
  ∀(t:(positiveShape n).Node)(k:Fin ((positiveShape n).many t))(c:Fin (degree n.obj.v))
    (i:Fin ((positiveShape n).width t)),(n.obj.m / (4*2^ar n.p)) ≤ i.val →
    T (address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val))=
      Payload.digit (Payload.positive (positiveAt n t))
        (PhysicalDigits.probe (positiveShape n) t k (positive_room n t)) 0 c.val i.val

def PositiveRead {δ:ℕ} (three:3≤δ) (T:Files.Word→Bool) (w:Files.Word) (j:RootJob δ):Prop:=
  ∀(t:(Boundary.Literal.Original.grid three j).z.points)(k:Fin ((Boundary.Literal.Original.grid three j).count t))
    (c:Fin (degree j.l.scale)) (i:Fin ((Boundary.Literal.Original.grid three j).w t)),
    (j.l.M / (4*2^j.l.a)) ≤ i.val → T (address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val))=
      Explicit.Positive.Original.numerical three j t k c i

private theorem moved_threshold {n m a b i k:ℕ} (mass:n=m) (arity:a=b) (site:i=k)
    (eligible:(m / (4*2^b)) ≤ k):(n / (4*2^a)) ≤ i:=by
  cases mass
  cases arity
  cases site
  exact eligible

variable {δ:ℕ} (three:3≤δ) (s:PositiveGrid.Large δ)

def reindexed (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t))
    (c:Fin (degree s.n.obj.v)) (i:Fin ((positiveShape s.n).width t)):Bool:=
  let j:=PositiveGrid.job three s
  let q:=PositiveGrid.ticket three s t k
  Explicit.Positive.Original.numerical three j q.1 q.2 (Fin.cast (PositiveGrid.basis three s).symm c)
    (Fin.cast (PositiveGrid.clock three s t).symm i)

set_option maxHeartbeats 30000 in
theorem positive_address (T:Files.Word→Bool) (w:Files.Word) (read:PositiveRead three T w (PositiveGrid.job three s))
    (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t))
    (c:Fin (degree s.n.obj.v)) (i:Fin ((positiveShape s.n).width t))
    (high:(s.n.obj.m / (4*2^ar s.n.p)) ≤ i.val):
    T (address w (tally t.val.val) (tally k.val) (tally c.val) (tally i.val))=reindexed three s t k c i:=by
  let j:=PositiveGrid.job three s
  let q:=PositiveGrid.ticket three s t k
  let a:=Fin.cast (PositiveGrid.basis three s).symm c
  let b:=Fin.cast (PositiveGrid.clock three s t).symm i
  have pointName:q.1.val.val=t.val.val:=PositiveGrid.listed three s t
  have probeName:q.2.val=k.val:=PositiveGrid.ticket_index three s t k
  have coeffName:a.val=c.val:=Fin.coe_cast (PositiveGrid.basis three s).symm c
  have bitName:b.val=i.val:=Fin.coe_cast (PositiveGrid.clock three s t).symm i
  have cut:(j.l.M / (4*2^j.l.a)) ≤ b.val:=
    moved_threshold (PositiveGrid.edges three s).symm (show j.l.a=ar s.n.p from rfl) bitName high
  exact (AddressFields.request T w pointName probeName coeffName bitName).symm.trans (read q.1 q.2 a b cut)

set_option maxHeartbeats 30000 in
theorem positive_value (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t))
    (c:Fin (degree s.n.obj.v)) (i:Fin ((positiveShape s.n).width t)):
    reindexed three s t k c i=Payload.digit (Payload.positive (positiveAt s.n t))
      (PhysicalDigits.probe (positiveShape s.n) t k (positive_room s.n t)) 0 c.val i.val:=by
  let j:=PositiveGrid.job three s
  let q:=PositiveGrid.ticket three s t k
  let g:=Boundary.Literal.Original.grid three j
  let field:=fun u v:ℕ=>(PermissionJetRingRegisters.array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 u).val.testBit v
  have numeric:reindexed three s t k c i=field c.val i.val:=
    AddressFields.read_cast field (PositiveGrid.basis three s).symm (PositiveGrid.clock three s t).symm c i
  exact numeric.trans (PositiveGrid.source_bit three s t k c i)

attribute [local irreducible] reindexed in
theorem positive_large (T:Files.Word→Bool) (w:Files.Word) (read:PositiveRead three T w (PositiveGrid.job three s)):
    PositiveAt T w s.n:=
  fun t k c i high=>(positive_address three s T w read t k c i high).trans (positive_value three s t k c i)

#print axioms positive_address
#print axioms positive_value
#print axioms positive_large
end Paper7.OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes
