import Paper7.AlgebraPermissionExposedReturnedPins
import Paper7.AlgebraPermissionTransferReplyFile

/-! One and the same ordinary fixed machine normalizes either the
designated original child or the complete original probe. All signed
range and unit hypotheses follow from that specific packed formula. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedReturnedSource
open DefinitionalCNF CNFCloning SourceSeats SourceFormula ExposureSeats
  PermissionExposedGeometry PermissionExposedReturnedPins PermissionExposedRun
  PermissionTransferReplyFile CircuitLanguages ReductionLanguages NativeBinary
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (G:CNF V) (g:Geometry G)
local notation "val_" => (PermissionUniversalSoft.soft (PermissionUniversalSoft.formula G) PermissionUniversalPath.mat : ℤ)

include g in
theorem size_ (used:Function.Surjective (owner G)) (p H dt:ℕ):
    0<precision G p H dt ∧ 2*(val_).natAbs<2^precision G p H dt:=by
  have big:0<PermissionExposedRun.total G:=(show 0<9 by decide).trans_le (room G)
  have wires:2*Fintype.card (Position G)≤PermissionExposedRun.total G:=by
    have eq:=PermissionExposedFile.padding G g;rw [mass_eq] at eq
    exact (Nat.le_add_left (m G) _).trans_eq eq
  have price:8*PermissionExposedRun.total G<precision G p H dt:=by
    have q:=Nat.mul_le_mul_left (8*PermissionExposedRun.total G) (show 2≤k G+2+1 by omega)
    unfold precision;nlinarith
  have rel:=PermissionUniversalPathHeight.fits 0 0 (PermissionExposedRun.total G) (precision G p H dt)
    (PermissionUniversalSoft.formula G) (PermissionUniversalFormula.boolean_rows G used) (by omega) (by simpa using wires) big price
  exact ⟨by omega,by simpa using rel⟩

noncomputable abbrev child {p:ℕ} (pol:ExposureSeats.Units g.slot→Bool) (n:ℕ):FinitePrecision.Word p:=
  PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol p n
noncomputable abbrev probe {p:ℕ} (pol:ExposureSeats.Units g.slot→Bool):FinitePrecision.Word p:=
  PermissionExposedProbe.probe G g.slot g.good pol p

omit [Fintype V] in
theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun t=>C*(t+1)^e) ∧
    ∀(X:Type) [Fintype X] (A:CNF X) (geo:Geometry A),Function.Surjective (owner A)→
    ∀(pol:ExposureSeats.Units geo.slot→Bool) (n p H dt w:ℕ),
    let P:=precision A p H dt
    let target:ℤ:=PermissionUniversalSoft.soft (PermissionUniversalSoft.formula A) PermissionUniversalPath.mat
    read f P w (Fintype.card (LocalPins A geo pol P)) (child A geo pol n) (localBits A geo pol P)=NativeBinary.encode w (target:FinitePrecision.Word w) ∧
    read f P w (Fintype.card (ExposureSeats.Units geo.slot)) (probe A geo pol) (indexBit pol)=NativeBinary.encode w (target:FinitePrecision.Word w):=by
  obtain ⟨D,out,f,C,e,printer,calc_⟩:=PermissionTransferReplyFile.normalized
  refine ⟨D,out,f,C,e,printer,?_⟩
  intro X _ G g used pol n p H dt w
  let P:=precision G p H dt
  obtain ⟨positive,bound⟩:=size_ G g used p H dt
  have zero:(2:FinitePrecision.Word P)^P=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^P)
  constructor
  · apply calc_ _ _ _ _ _ _ positive bound
    rw [child_unit G g pol P]
    exact PermissionExposedWord.actual G g.slot g.good g.l g.c g.load 0 g.core pol P n
  · apply calc_ _ _ _ _ _ _ positive bound
    rw [probe_unit G g pol P]
    exact PermissionExposedProbe.actual G g.slot g.good g.l g.c g.load 0 g.core pol P P (by rw [pow_succ,zero,zero_mul])

#print axioms size_
#print axioms ordinary
end Paper7.PermissionExposedReturnedSource
