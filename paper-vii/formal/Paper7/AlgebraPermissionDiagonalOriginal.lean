import Paper7.AlgebraPermissionDiagonalGeometry
import Paper7.AlgebraPermissionDiagonalPath
import Paper7.AlgebraPermissionDiagonalChild
import Paper7.AlgebraPermissionUniversalPathRead

/-! At the reserved original source address the actual word returns
one scalar with only its enumerated powers of two, three and five.
Its centered signed representative and Lucas residue recover the
ordinary input count. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionDiagonalOriginal
open DefinitionalCNF CNFCloning SourceFormula SourceSeats PermissionDiagonalGeometry PermissionDiagonalLayout
  PermissionDiagonalOrder PermissionDiagonalPairing PermissionUniversalPath PermissionUniversalSoft
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j:ℕ) (p:ℕ)
local notation "P" => all_ F j
local notation "γ" => gamma F j
local notation "I" => ids F j
local notation "Gf" => G F j
local notation "ow" => sideOwner (G F j)
local notation "T" => PermissionUniversalWord.old (G F j) p
noncomputable abbrev k₀:=Fintype.card (Position (G F j))+Fintype.card (PermissionDiagonalGeometry.Spare F j)
noncomputable abbrev b₅:=Fintype.card (PermissionDiagonalGeometry.Spare F j)
noncomputable abbrev b₃:=Fintype.card (PermissionDiagonalChecks.FCol γ I P ow T (γ 0))-b₅ F j
noncomputable def word (rank:ℕ):FinitePrecision.Word p:=PermissionDiagonalChild.value γ I P ow T rank

theorem physical (rank:ℕ):word F j p rank=
    (((PermissionUniversalPathRead.padding (b₃ F j p) (b₅ F j) 0:ℕ):ℤ)*
      ((2:ℤ)^(k₀ F j)*soft (formula F) (mat^(j+1))):ℤ):=by
  rw [word,PermissionDiagonalChild.child γ I P ow T (TruncatedProbeMenu.reduce p) rank,
    PermissionDiagonalMasked.contract,PermissionDiagonalPath.word]
  dsimp only [PermissionUniversalPathRead.padding,b₃,b₅,k₀]
  push_cast;ring

theorem budget:2*k₀ F j≤mass_ F j ∧ 2*((j+1)*Fintype.card (Position F))≤mass_ F j:=by
  have m:=counts F j
  let e:PermissionDiagonalGeometry.Spare F j↪Units F j:=
    ⟨fun u=>.inl (.inr u),fun _ _ eq=>Sum.inr.inj (Sum.inl.inj eq)⟩
  have le:=Fintype.card_le_of_embedding e
  have lines:=paired F j
  have n:Fintype.card (Keep F j)=Fintype.card (Position F)*(j+1):=by rw [Fintype.card_prod,Fintype.card_fin]
  rw [n,Nat.mul_comm (Fintype.card (Position F)) (j+1)] at lines
  dsimp only [k₀];omega

theorem recovers (rank n count:ℕ) (used:Function.Surjective (owner F))
    (models:Fintype.card {x:V→Bool // Holds F x}=count) (bound:count≤2^n)
    (long:n+2≤j+1) (width:8*mass_ F j<p):
    PermissionUniversalPathRead.read p (j+1) (k₀ F j) (b₃ F j p) (b₅ F j) 0
      (Fintype.card (Position F)) (word F j p rank)=count:=by
  rw [physical]
  exact PermissionUniversalPathRead.original (formula F) n j (k₀ F j) (b₃ F j p) (b₅ F j) 0
    (mass_ F j) p count (PermissionUniversalFormula.boolean_rows F used)
    (by rw [PermissionUniversalFormula.models,models]) bound long (budget F j).1 (budget F j).2
    (by unfold mass_ PermissionUniversalSchedule.mass;positivity) width

#print axioms physical
#print axioms budget
#print axioms recovers
end Paper7.PermissionDiagonalOriginal
