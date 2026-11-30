import Paper7.AlgebraPermissionDiagonalOutside
import Paper7.AlgebraPermissionDiagonalSource

/-! The complete actual deformation at the same fixed undeformed
predecessor address. All nonzero crossing choices vanish. Its odd
power of three additionally counts every exterior filler column. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionDiagonalProbe
open Finset DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposedOrdinary NativeNetwork
  NativeTiles NativePackets NativeCauchy SubdivisionSpin MeshRatio ZeroMode
  PermissionDiagonalGeometry PermissionDiagonalLayout PermissionDiagonalOrder PermissionDiagonalOriginal
  PermissionUniversalPath PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j p:ℕ)
local notation "P" => PermissionDiagonalPairing.all_ F j
local notation "γ" => gamma F j
local notation "I" => ids F j
local notation "ow" => sideOwner (G F j)
local notation "T" => PermissionUniversalWord.old (G F j) p
local notation "L" => packing γ I P ow T
local notation "O" => groups γ I P ow T
local notation "S" => (symbols (b:=copies_ F j) (r:=64) (0:Fin (order_ F j+2)))
local notation "t" => prev (order_ F j+2)
local notation "ha" => PermissionUniversalStrandOwners.pos (order_ F j)
local notation "R" => FinitePrecision.Word p
noncomputable abbrev probe:R:=deformation (L).P (leftValue L) (rightValue L) (weights (L).P t 0)
noncomputable def exterior:ℕ:=∑g:Fin 64,if g=γ 0 then 0 else Fintype.card (PermissionDiagonalChecks.FCol γ I P ow T g)
local notation "ext₃" => exterior F j p

theorem product (rank:ℕ) (nil:(2:R)^(rank+1)=0):
    probe F j p=(3:R)^ext₃*word F j p rank:=by
  unfold probe
  rw [ZeroMode.complete L O S ha t 0 (TruncatedProbeMenu.reduce p) nil (printed 0)
    (PermissionUniversalStrandOwners.active _) (MeshRatio.crossing_zero (O).tiles S (printed 0) ha t (PermissionUniversalStrandOwners.active _))]
  let f (g:Fin 64):ℕ:=if g=γ 0 then 0 else Fintype.card (PermissionDiagonalChecks.FCol γ I P ow T g)
  have term (g:Fin 64):PermissionDiagonalOutside.value γ I P ow T g rank=
      ((3:R)^(f g))*(if g=γ 0 then word F j p rank else 1):=by
    by_cases h:g=γ 0
    · subst g;simp [f];rfl
    · rw [PermissionDiagonalOutside.child γ I P ow T g h (TruncatedProbeMenu.reduce p),if_neg h,mul_one]
      simp [f,h]
  change (∏g,PermissionDiagonalOutside.value γ I P ow T g rank)=_
  simp_rw [term];rw [prod_mul_distrib,prod_pow_eq_pow_sum];simp [exterior,f]

theorem physical (rank:ℕ) (nil:(2:R)^(rank+1)=0):probe F j p=
    (((PermissionUniversalPathRead.padding (ext₃+b₃ F j p) (b₅ F j) 0:ℕ):ℤ)*
      ((2:ℤ)^(k₀ F j)*soft (formula F) (mat^(j+1))):ℤ):=by
  rw [product F j p rank nil,PermissionDiagonalOriginal.physical]
  dsimp only [PermissionUniversalPathRead.padding]
  push_cast;rw [pow_add];ring

#print axioms product
#print axioms physical
end Paper7.PermissionDiagonalProbe
