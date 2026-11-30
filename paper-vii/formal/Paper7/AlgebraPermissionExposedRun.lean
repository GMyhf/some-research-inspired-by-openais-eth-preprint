import Paper7.AlgebraPermissionExposedFile

/-! The actual source recipient precision and the same signed geometry
for an arbitrary input formula at the negative-one address. -/
namespace Paper7.PermissionExposedRun
open DefinitionalCNF CNFCloning SourceSeats ExposureSeats PermissionExposedGeometry
open scoped Classical
variable {V:Type} [Fintype V] (G:CNF V)
noncomputable def total:ℕ:=PermissionUniversalSchedule.mass (PermissionUniversalLinearSize.exp (s G) (m G))
noncomputable def precision (p H dt:ℕ):ℕ:=p+8*H*dt+8*total G*(k G+2+1)
variable (g:Geometry G) (pol:ExposureSeats.Units g.slot→Bool)

noncomputable def value (n p H dt:ℕ):ℤ:=
  let w:=precision G p H dt
  let u:=PermissionExposedWord.unit w (PermissionExposedWord.plus G g.slot g.good g.l g.c g.load 0 pol w)
    (PermissionExposedWord.minus G g.slot g.good g.l g.c g.load 0 pol w)
  (((u⁻¹:(FinitePrecision.Word w)ˣ):FinitePrecision.Word w)*
    PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol w n).valMinAbs

theorem physical (used:Function.Surjective (owner G)) (n p H dt:ℕ):
    value G g pol n p H dt=PermissionUniversalSoft.soft (PermissionUniversalSoft.formula G) PermissionUniversalPath.mat:=by
  have big:0<total G:=(show 0<9 by decide).trans_le (room G)
  have wires:2*Fintype.card (Position G)≤total G:=by
    have eq:=PermissionExposedFile.padding G g;rw [mass_eq] at eq
    exact (Nat.le_add_left (m G) _).trans_eq eq
  have price:8*total G<precision G p H dt:=by
    have q:=Nat.mul_le_mul_left (8*total G) (show 2≤k G+2+1 by omega)
    unfold precision;nlinarith
  exact PermissionExposedWord.recovered G g.slot g.good g.l g.c g.load 0 g.core pol
    (precision G p H dt) n (total G) used wires big price

#print axioms physical
end Paper7.PermissionExposedRun
