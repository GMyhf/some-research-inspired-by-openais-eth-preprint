import Paper7.AlgebraPermissionExposedOriginal
import Paper7.AlgebraPermissionDiagonalProbe

/-! The same nonreflected fixed negative-one query can return its
complete probe. All exterior children supply their actual public odd
unit and the unique hard child supplies the signed sample. -/
namespace Paper7.PermissionExposedProbe
open Finset DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats ExposedOrdinary NativeNetwork
  NativeTiles NativePackets NativeCauchy SubdivisionSpin MeshRatio PermissionUniversalLocal PermissionUniversalSoft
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
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "t" => prev (k+2)
local notation "ha" => PermissionUniversalStrandOwners.pos k

noncomputable def unitAt (h:Fin r):Wˣ:=PermissionExposedWord.unit p
  (PermissionExposedWord.plus G slot good l c load h pol p) (PermissionExposedWord.minus G slot good l c load h pol p)
noncomputable abbrev probe:W:=deformation (L).P (leftValue L) (rightValue L) (weights (L).P t 0)

include core in
theorem term (h:Fin r) (n:ℕ):PermissionExposedWord.child G slot good l c load h pol p n=
    (unitAt G slot good l c load pol p h:W)*(if h=g then ((soft (formula G) PermissionUniversalPath.mat:ℤ):W) else 1):=by
  by_cases eq:h=g
  · subst h;rw [if_pos rfl];exact PermissionExposedWord.actual G slot good l c load g core pol p n
  · have active:=PermissionUniversalStrandOwners.active (k+2)
    have hit:=PermissionExposedSoftChild.matched (n:=n) (sideOwner G) T pol L O S ha t (printed 0) active D h 0
      (PermissionUniversalMatrix.previous (TruncatedProbeMenu.reduce p) (L).P)
    rw [if_neg (show h≠(D).core from eq),PermissionExposedWord.public_factor] at hit
    simpa only [PermissionExposedWord.child,Fin.val_zero,if_neg eq,unitAt] using hit

include core in
theorem actual (n:ℕ) (nil:(2:W)^(n+1)=0):probe G slot good pol p=
    ((∏h:Fin r,unitAt G slot good l c load pol p h:Wˣ):W)*((soft (formula G) PermissionUniversalPath.mat:ℤ):W):=by
  unfold probe
  rw [ZeroMode.complete L O S ha t 0 (TruncatedProbeMenu.reduce p) nil (printed 0)
    (PermissionUniversalStrandOwners.active _) (MeshRatio.crossing_zero (O).tiles S (printed 0) ha t (PermissionUniversalStrandOwners.active _))]
  change (∏h:Fin r,PermissionExposedWord.child G slot good l c load h pol p n)=_
  simp_rw [term G slot good l c load g core pol p]
  rw [prod_mul_distrib];simp

include core in
theorem recovered (used:Function.Surjective (owner G)) (n M:ℕ) (nil:(2:W)^(n+1)=0)
    (ports:2*Fintype.card (Position G)≤M) (large:0<M) (width:8*M<p):
    let U:=∏h:Fin r,unitAt G slot good l c load pol p h
    (((U⁻¹:Wˣ):W)*probe G slot good pol p).valMinAbs=soft (formula G) PermissionUniversalPath.mat:=by
  dsimp only
  rw [actual G slot good l c load g core pol p n nil,←mul_assoc,Units.inv_mul,one_mul]
  apply PermissionUniversalDecode.center
  have fit:=PermissionUniversalPathHeight.fits 0 0 M p (formula G) (PermissionUniversalFormula.boolean_rows G used) (by omega) (by simpa using ports) large width
  simpa using fit

#print axioms actual
#print axioms recovered
end Paper7.PermissionExposedProbe
