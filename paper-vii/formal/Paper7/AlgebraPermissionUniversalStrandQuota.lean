import Paper7.AlgebraPermissionUniversalStrandChild

/-! Every ordered complete label class contains exactly the source load.
The same actual network has one hard Boolean model extension through
each subdivision and through every independently signed padding unit. -/
namespace Paper7.PermissionUniversalStrandQuota
open SourceSeats ExposureSeats ExposedOrdinary PermissionUniversalStrandLayout
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R] {k r b:ℕ}
  (P:A×Bool≃E×Bool) (loc:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (loc e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
  (l:V→Word (k+2) r) (c:E→Word (k+2) r) (load:∀q,cell (seat (loc q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (P (u,false)).1=c (P (u,true)).1)
local notation "N" => net (A:=A) loc own T
local notation "ρ" => PermissionUniversalStrand.positions P loc good
local notation "row" => PermissionUniversalStrandLayout.rowWords P loc good l
local notation "col" => PermissionUniversalStrandLayout.colWords P loc good c

include load bundle in
theorem true_load (u:Cell (k+2) r):Fintype.card {q:(N).E // (row ((N).left q),col ((N).right q))=u}=b*4*2^(k+2):=by
  let e:{z:Seat (k+2) r b // cell z=u} ≃ {q:(N).E // (row ((N).left q),col ((N).right q))=u}:=
    Equiv.subtypeEquiv (ρ).symm (fun z=>⟨fun h=>(labels P loc good own T l c load bundle z).trans h,
      fun h=>(labels P loc good own T l c load bundle z).symm.trans h⟩)
  exact (Fintype.card_congr e).symm.trans (class_size u)

include P good in
theorem padding_lines:2*Fintype.card (PermissionUniversalStrand.Units (A:=A) loc)=
    Fintype.card (Seat (k+2) r b)-2*Fintype.card E:=by
  have y:=Fintype.card_congr ρ
  change Fintype.card ((E×Bool)⊕(PermissionUniversalStrand.Units (A:=A) loc×Bool))=_ at y
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at y
  omega

#print axioms true_load
#print axioms padding_lines
end Paper7.PermissionUniversalStrandQuota
