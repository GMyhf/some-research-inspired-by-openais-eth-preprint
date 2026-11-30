import Paper7.AlgebraPermissionDiagonalSource
import Paper7.AlgebraPermissionUniversalMarkedLinear

/-! The pure-diagonal layout applied to the actual recognizable
opposite units. The padded ordinary root has no models, while its
complete nonzero marked child recovers the original input count. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionDiagonalMarked
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal PermissionDiagonalSource
  PermissionUniversalSoft PermissionUniversalPath PermissionUniversalMarkedCNF PermissionUniversalAugmentedSize
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G₀" => encode F
local notation "M₀" => marked (encode F)
local notation "n" => Fintype.card V
local notation "j" => Fintype.card V+1

theorem recovered (rank p H dt:ℕ):
    let w:=sourceWidth M₀ j p H dt
    (∀x,¬Holds (file M₀ j) x) ∧
    PermissionUniversalMarkedLinear.read w (n+2) (k₀ M₀ j) (b₃ M₀ j w) (b₅ M₀ j) 0 (old G₀)
      (word M₀ j w rank)=Fintype.card {x:V→Bool //Holds F x}:=by
  let w:=sourceWidth M₀ j p H dt
  let K:=k₀ M₀ j
  let d:=n+2
  refine ⟨fun x hx=>terminal G₀ _ ((models M₀ j) ⟨x,hx⟩).property,?_⟩
  have b:=budget M₀ j
  have fit:=PermissionUniversalPathHeight.fits j K (mass_ M₀ j) w (formula M₀)
    (PermissionUniversalFormula.boolean_rows M₀ (PermissionUniversalMarkedInstance.used (PermissionUniversalSize.positive_occ F)))
    b.1 b.2 (by unfold mass_ PermissionUniversalSchedule.mass;positivity) (precision M₀ j p H dt)
  have mark:soft (formula M₀) (mat^d)=soft (formula G₀) (mat^d)*(-2*(seq (2*d)).1):=by
    rw [factor,←PermissionUniversalMark.spin,PermissionUniversalMark.path_factor]
  have nz:-2*(seq (2*d)).1≠0:=by rw [←PermissionUniversalMark.path_factor];exact PermissionUniversalMark.path_nonzero n
  have bh:Fintype.card {x:V→Bool //Holds F x}<modulus d:=(PermissionUniversalFormula.limit F).trans_lt (valid n)
  have cut:=PermissionUniversalPathRead.clear w K (b₃ M₀ j w) (b₅ M₀ j) 0 (soft (formula M₀) (mat^d)) fit
  rw [physical];dsimp only [PermissionUniversalMarkedLinear.read]
  rw [cut]
  change ((-(seq d).2:ZMod (modulus d))^(old G₀)*((soft (formula M₀) (mat^d)/(-2*(seq (2*d)).1):ℤ):ZMod (modulus d))).val=_
  rw [mark,Int.mul_ediv_cancel _ nz,PermissionUniversalPath.decode,PermissionUniversalFormula.models,
    Fintype.card_congr (solutionEquiv F),Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt bh]

#print axioms recovered
end Paper7.PermissionDiagonalMarked
