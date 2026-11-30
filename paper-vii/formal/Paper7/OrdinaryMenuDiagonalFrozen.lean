import Paper7.OrdinaryMenuDiagonalOriginal
import Paper7.NativeLocalDeformation
import Paper7.FinitePrecisionMenuRecovery
/-! The exact four-slot layout is a certified source root. It lives on the
same network as the hiding certificate. Every separated list of the prescribed
length reconstructs the exposed residue at zero, even if it omits zero. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open NativeNetwork NativePackets NativeShadow NativeMesh SourceSeats ExposedOrdinary ModeLabels
open scoped Classical BigOperators
variable {u:ℕ} {S R E V:Type} [CommRing S] [CommRing R] [Fintype E] [Fintype V]
  (own:E×Bool→V) (s:ℕ) (k:ℕ) (active:Schedule.dim s (Fintype.card E)=k+2) (T:OrdinaryMenu.Tensors own R)
local notation "P" => packed own s k active T
local notation "G" => OrdinaryMenu.graph (h:=nQ (E:=E) s) own (oldL k) (oldC k) T
local notation "E₀" => physical own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T
local notation "R₀" => globalRow own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T
local notation "C₀" => globalCol own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T
local notation "bounds" => labels_same own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T
abbrev physicalSize (k s:ℕ) (E:Type) [Fintype E]:ℕ:=wires (full (k+2) (pages (k+2) 64 (2*nB (E:=E) s k)))

variable (hu:0<u) (ua:u≤k+2)
def visible (enough:u≤physicalSize k s E)
    (nodes:Points (k+2) u→Fin (physicalSize k s E*(2^((k+2)+1)-1)+1)→S)
    (sep:∀t,NativeProbes.Separated (nodes t)):Frozen S G:=by
  exact SourceSeats.root G E₀ R₀ C₀ bounds (show 0<k+2 by omega) hu ua enough nodes sep
variable (enough:u≤physicalSize k s E)
  (nodes:Points (k+2) u→Fin (physicalSize k s E*(2^((k+2)+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t))
theorem visible_layout:(visible own s k active T hu ua enough nodes sep).F=P:=rfl
theorem visible_owner (t:Points (k+2) u):(visible own s k active T hu ua enough nodes sep).views t=
    owners_ own s k active T ⟨_,t.property.2.trans_le ua⟩:=rfl
def hidden (enough:u≤physicalSize k s E)
    (nodes:Points (k+2) u→Fin (physicalSize k s E*(2^((k+2)+1)-1)+1)→S)
    (sep:∀t,NativeProbes.Separated (nodes t)):Frozen S G:=by
  exact StrongMenu.root own (oldL k) (oldC k) T (show 0<k+2 by omega) (fill own s k active) hu ua enough nodes sep

include active in
theorem separated_window (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0)
    (points:Fin (wires (P).P*(2^((k+2)+1)-1)+1)→R) (separated:NativeProbes.Separated points):
    (NativeProbes.interpolate points (fun j=>deformation (P).P (leftValue P) (rightValue P)
      (weights (P).P (NativePackets.origin (k+2)+1) (points j)))).eval 0=
    contraction (SourceHost.subdivide own T):=by
  let t:=NativePackets.origin (k+2)+1
  let Y:=NativeLocalDeformation.polynomial P t
  have measured (j):deformation (P).P (leftValue P) (rightValue P) (weights (P).P t (points j))=Y.eval (points j):=
    (NativeLocalDeformation.evaluated P t _).symm
  change (NativeProbes.interpolate points _).eval 0=_
  rw [show (fun j=>deformation (P).P (leftValue P) (rightValue P) (weights (P).P t (points j)))=fun j=>Y.eval (points j) from funext measured]
  rw [NativeProbes.interpolate_exact points separated Y (Nat.lt_succ_of_le (NativeLocalDeformation.degree P t)),NativeLocalDeformation.evaluated]
  exact same_complete own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T φ hp
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.visible
#print axioms Paper7.OrdinaryMenuDiagonal.hidden
#print axioms Paper7.OrdinaryMenuDiagonal.separated_window
