import Paper7.AlgebraPermissionExposedSoftChild
import Paper7.AlgebraPermissionUniversalWord
import Paper7.AlgebraPermissionUniversalPathHeight

/-! The original, nonreflected four-seat placement at the one public
address. Its full signed word decodes the exact integer soft response. -/
namespace Paper7.PermissionExposedWord
open Finset DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats ExposedOrdinary NativeNetwork
  NativePackets NativeCauchy MeshRatio PermissionUniversalLocal PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] {k r b:ℕ} (G:CNF V)
  (slot:Position G×Bool↪Segment k r b) (good:∀e,Core (cell (seat (slot e) 0)))
  (l:Nodes G→Word (k+2) r) (c:Position G→Word (k+2) r)
  (load:∀q,cell (seat (slot q) 0)=originalClass (sideOwner G) l c q)
  (g:Fin r) (core:∀v,l v 0=g) (pol:Units slot→Bool) (p:ℕ)
local notation "T" => PermissionUniversalWord.old G p
local notation "L" => packing (sideOwner G) slot good T pol
local notation "O" => groups (sideOwner G) l c slot good load T pol 0
local notation "D" => plan slot good (sideOwner G) T pol l c load g core
local notation "W" => FinitePrecision.Word p
local notation "Bₚ" => Pin (sideOwner G) T pol L O g
noncomputable def plus:ℕ:=#(univ.filter (fun u:Bₚ=>pol u.val=true))
noncomputable def minus:ℕ:=#(univ.filter (fun u:Bₚ=>pol u.val≠true))

noncomputable def unit (p a b:ℕ):(FinitePrecision.Word p)ˣ:=
  (-1)^a*(ZMod.unitOfCoprime 3 ((Nat.coprime_two_right.mpr (by decide:Odd 3)).pow_right p))^b

theorem public_factor:PermissionExposedSoftChild.unitFactor (sideOwner G) T pol L O g=
    (unit p (plus G slot good l c load g pol p) (minus G slot good l c load g pol p):W):=by
  unfold PermissionExposedSoftChild.unitFactor
  rw [prod_ite];simp only [prod_const,unit,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
  rfl

noncomputable def child (n:ℕ):W:=contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega)
  (prev (k+2)) (0:W) L O (ZeroMode.empty _ 0 n) g)

include core in
theorem actual (n:ℕ):child G slot good l c load g pol p n=
    (unit p (plus G slot good l c load g pol p) (minus G slot good l c load g pol p):W)*
      ((soft (formula G) PermissionUniversalPath.mat:ℤ):W):=by
  have active:ModeLabels.Active 0 (prev (k+2)):=by refine ⟨-1,?_⟩;rw [prev_node];norm_num
  have h:=PermissionExposedSoftChild.matched (n:=n) (sideOwner G) T pol L O (symbols 0)
    (show 0<k+2 by omega) (prev (k+2)) (printed 0) active D g 0
    (PermissionUniversalMatrix.previous (TruncatedProbeMenu.reduce p) (L).P)
  rw [if_pos (show g=(D).core from rfl),public_factor] at h
  unfold child
  apply Eq.trans (by simpa only [Fin.val_zero] using h)
  congr 1
  let φ:=Int.castRingHom W
  change soft (weights (sideOwner G) T) (edge (-1:W))=φ (soft (formula G) PermissionUniversalPath.mat)
  rw [mapped];apply congrArg₂ soft
  · funext z;simp [PermissionUniversalLocal.weights,PermissionUniversalWord.old,formula,φ]
  · ext i j;simpa only [PermissionUniversalPath.mat,map_neg,map_one] using (maps φ (-1:ℤ) i j).symm

include core in
theorem recovered (n M:ℕ) (used:Function.Surjective (owner G))
    (ports:2*Fintype.card (Position G)≤M) (large:0<M) (width:8*M<p):
    let u:=unit p (plus G slot good l c load g pol p) (minus G slot good l c load g pol p)
    ((((u⁻¹:(W)ˣ):W)*child G slot good l c load g pol p n).valMinAbs)=soft (formula G) PermissionUniversalPath.mat:=by
  dsimp only
  rw [actual G slot good l c load g core pol p,←mul_assoc,Units.inv_mul,one_mul]
  apply PermissionUniversalDecode.center
  have fit:=PermissionUniversalPathHeight.fits 0 0 M p (formula G) (PermissionUniversalFormula.boolean_rows G used) (by omega) (by simpa using ports) large width
  simpa using fit

#print axioms actual
#print axioms recovered
end Paper7.PermissionExposedWord
