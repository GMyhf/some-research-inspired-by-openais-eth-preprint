import Paper7.AlgebraPermissionUniversalLinearGeometry
import Paper7.AlgebraPermissionUniversalPathRead

/-! The actual fixed predecessor address on the measured linear-size
ordinary layout. Its padding exponents are computed from physical
occupied and adjacent segments; only the ring word is returned. -/
namespace Paper7.PermissionUniversalLinearChild
open DefinitionalCNF CNFCloning SourceFormula PermissionUniversalAugmentedSize PermissionUniversalLinearRanges
  PermissionUniversalLinearGeometry PermissionUniversalStrandOwners PermissionUniversalStrandCheck
  PermissionUniversalSoft PermissionUniversalPath
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (n:ℕ) (g:Geometry F n) (p:ℕ)
local notation "P" => PermissionUniversalRealignedCNF.links F (pairs n)
local notation "G" => aug F n
local notation "T" => PermissionUniversalWord.old G p
local notation "C" => column F n g
local notation "Q" => coherent F n g
local notation "FC" => FCol P g.slot g.good (sideOwner G) T g.row C g.load Q (0:Fin 64)

noncomputable def b5:ℕ:=Fintype.card {u:Position F×PermissionUniversalAux.Target (2*pairs n) //Live P g.slot u}
noncomputable def b3:ℕ:=Fintype.card FC-b5 F n g
noncomputable abbrev k0:=Fintype.card (Position G)
noncomputable abbrev b19:=pairs n*old F
noncomputable def word (rank:ℕ):FinitePrecision.Word p:=
  PermissionUniversalStrandChild.value P g.slot g.good (sideOwner G) T g.row C g.load Q 0 rank

theorem physical (rank:ℕ):word F n g p rank=
    (((PermissionUniversalPathRead.padding (b3 F n g p) (b5 F n g) (b19 F n):ℕ):ℤ)*
      ((2:ℤ)^(k0 F n)*soft (formula F) (mat^(length_ n))):ℤ):=by
  rw [word,PermissionUniversalStrandChild.child P g.slot g.good (sideOwner G) T g.row C g.load Q 0 g.left
    (fun e=>g.right _) (TruncatedProbeMenu.reduce p) rank,PermissionUniversalRealignedCNF.word]
  dsimp only [PermissionUniversalPathRead.padding,b3,b5,b19,k0,length_,old]
  push_cast
  ring

theorem recovers (rank count:ℕ) (many:n≤old F) (used:Function.Surjective (owner F))
    (models:Fintype.card {x:V→Bool // Holds F x}=count) (bounded:count≤2^n) (width:8*m F n<p):
    PermissionUniversalPathRead.read p (length_ n) (k0 F n) (b3 F n g p) (b5 F n g)
      (b19 F n) (old F) (word F n g p rank)=count:=by
  rw [physical]
  have r:=ranges F n many
  exact PermissionUniversalPathRead.original (formula F) n (2*pairs n) (k0 F n) (b3 F n g p) (b5 F n g)
    (b19 F n) (m F n) p count (PermissionUniversalFormula.boolean_rows F used)
    (by rw [PermissionUniversalFormula.models,models]) bounded (selected n).1 r.2.2.1 r.2.1
    (by unfold m PermissionUniversalSchedule.mass;positivity) width

#print axioms physical
#print axioms recovers
end Paper7.PermissionUniversalLinearChild
