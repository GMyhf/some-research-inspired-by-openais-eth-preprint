import Paper7.AlgebraPermissionUniversalLinearChild
import Paper7.AlgebraPermissionUniversalLiteralPadding
import Paper7.AlgebraPermissionUniversalStrandQuota

/-! The final literal list names exactly the negative units of this
particular four-slot mesh. Its record count, hard value, and full
cell quotas refer to the same layout and padded formula. -/
namespace Paper7.PermissionUniversalLinearFile
open DefinitionalCNF CNFCloning SourceFormula SourceSeats NativeNetwork PermissionUniversalAugmentedSize
  PermissionUniversalLinearRanges PermissionUniversalLinearGeometry
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (n:ℕ) (g:Geometry F n)
local notation "G" => aug F n
local notation "P" => PermissionUniversalRealignedCNF.links F (pairs n)
local notation "Tgt" => Position F×PermissionUniversalAux.Target (2*pairs n)
abbrev Units:=PermissionUniversalStrand.Units (A:=Tgt) g.slot
noncomputable abbrev file:=PermissionUniversalLiteralPadding.finalFormula G (Units F n g)
noncomputable abbrev net (p:ℕ):=PermissionUniversalStrandLayout.net (A:=Tgt) g.slot (sideOwner G) (PermissionUniversalWord.old G p)

noncomputable def models:{z:(PermissionUniversalAuxCNF.Var F (pairs n)⊕Units F n g)→Bool //Holds (file F n g) z}≃{x:V→Bool //Holds F x}:=
  (PermissionUniversalLiteralPadding.models G (Units F n g)).trans (PermissionUniversalAuxCNF.solution F (pairs n))

theorem hard (p:ℕ):contraction (net F n g p)=(Fintype.card {x:V→Bool // Holds F x}:FinitePrecision.Word p):=by
  let T:=PermissionUniversalWord.old G p
  have eq:T=physicalTable G (fun _ _=>(1:FinitePrecision.Word p)):=by
    funext v z;exact PermissionUniversalWord.actual_old G v z
  change contraction (ExposedOrdinary.network (sideOwner G) T (fun _:Units F n g=>false))=_
  rw [eq,PermissionUniversalLiteralPadding.hard,Fintype.card_congr (models F n g)]

theorem width (three:∀C∈F,C.length≤3):∀C∈file F n g,C.length≤3:=
  PermissionUniversalLiteralPadding.width G _ (PermissionUniversalAuxCNF.three F (pairs n) three)

theorem count_lines:2*Fintype.card (Units F n g)=m F n-m1 F n:=by
  have q:=PermissionUniversalStrandQuota.padding_lines P g.slot g.good
  rw [PermissionUniversalLinearGeometry.size] at q;exact q

theorem records (many:n≤old F):
    Fintype.card (PermissionUniversalAuxCNF.Var F (pairs n)⊕Units F n g)+(file F n g).length=m F n+s1 F n-m1 F n ∧
    Nat.clog 2 (Fintype.card (PermissionUniversalAuxCNF.Var F (pairs n)⊕Units F n g)+(file F n g).length)=lm F n:=by
  have y:=(PermissionUniversalLiteralPadding.sizes G (Units F n g)).2
  change _=s1 F n+2*Fintype.card (Units F n g) at y
  rw [count_lines] at y
  have r:=ranges F n many
  have equal:s1 F n+(m F n-m1 F n)=m F n+s1 F n-m1 F n:=by omega
  exact ⟨y.trans equal,by rw [y,equal];exact r.2.2.2.1⟩

theorem quota (p:ℕ) (u:Cell (k F n+2) 64):
    let N:=net F n g p
    Fintype.card {q:N.E // (PermissionUniversalStrandLayout.rowWords P g.slot g.good g.row (N.left q),
      PermissionUniversalStrandLayout.colWords P g.slot g.good (column F n g) (N.right q))=u}=b F n*4*2^(k F n+2):=
  PermissionUniversalStrandQuota.true_load P g.slot g.good (sideOwner G) (PermissionUniversalWord.old G p)
    g.row (column F n g) g.load (coherent F n g) u

#print axioms hard
#print axioms records
#print axioms quota
end Paper7.PermissionUniversalLinearFile
