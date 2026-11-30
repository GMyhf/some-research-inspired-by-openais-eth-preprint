import Paper7.AlgebraPermissionExposedRun
import Paper7.AlgebraPermissionTransferResponse

/-! The same fixed negative-one child of each actual ordinary query
returns the exact value of the original homogeneous form at that
grid point. The rational recovery weights are public in h alone. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedOriginal
open Finset DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats PermissionExposedGeometry
  PermissionClauseSubdivision PermissionClausePath PermissionTransferRank PermissionTransferResponse
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)
local notation "h" => Fintype.card (Position F)

def lettersOf (x:Sample h):List (Fin 3):=letters x.1.val x.2.1.val x.2.2.val
def path (x:Sample h):Fin (lettersOf F x).length→Fin 3:=fun j=>(lettersOf F x)[j]
noncomputable abbrev query (x:Sample h):=actual F (path F x)

omit [Fintype V] in
theorem used_query (used:Function.Surjective (owner F)) (x:Sample h):Function.Surjective (owner (query F x)):=by
  intro w
  have ok:0<Fintype.card (Fiber (query F x) w):=by
    rcases w with v|⟨e,j⟩
    · rw [PermissionClauseDegrees.occurrence]
      exact Fintype.card_pos_iff.mpr ⟨⟨_,(used v).choose_spec⟩⟩
    · rw [PermissionClauseDegrees.fresh];decide
  obtain ⟨q⟩:=Fintype.card_pos_iff.mp ok;exact ⟨q.val,q.property⟩

theorem geometry (old:∀v,Fintype.card (Fiber F v)≤3) (three:∀D∈F,D.length≤3) (x:Sample h):
    Nonempty (Geometry (query F x)):=by
  apply available _ _ (PermissionClauseSubdivision.width F _ three)
  rintro (v|⟨e,j⟩)
  · rw [PermissionClauseDegrees.occurrence];exact old v
  · rw [PermissionClauseDegrees.fresh];decide

theorem quadratic (x:Sample h):
    Fintype.card (Seat (k (query F x)+2) 64 (b (query F x)))≤
    (3*(2^131072+2*PermissionUniversalLinearSize.constant))*(Fintype.card V+F.length+36*h^2+2*h+2):=by
  let G:=query F x
  have sizes:=PermissionClauseSubdivision.size F (path F x)
  have inc:=PermissionClauseDegrees.ports F (path F x)
  have len:(lettersOf F x).length≤6*h:=length x.1 x.2.1 x.2.2
  apply (linear G).trans;apply Nat.mul_le_mul_left
  change Fintype.card (Var F (lettersOf F x).length)+(query F x).length+2*Fintype.card (Position (query F x))+2≤_
  rw [inc,sizes.2,sizes.1]
  have bound:=Nat.mul_le_mul_left h len;nlinarith

theorem at_point (x:Sample h) (g:Geometry (query F x)) (pol:ExposureSeats.Units g.slot→Bool)
    (used:Function.Surjective (owner F)) (n p H dt:ℕ):
    PermissionExposedRun.value (query F x) g pol n p H dt=
      PermissionUniversalSoft.soft (PermissionUniversalSoft.formula F) (integer x):=by
  exact (PermissionExposedRun.physical (query F x) g pol (used_query F used x) n p H dt).trans
    (PermissionClausePathSource.query F x.1.val x.2.1.val x.2.2.val)

theorem queries (used:Function.Surjective (owner F)) (geom:∀u:Sample h,Geometry (query F u))
    (signs:∀u:Sample h,Units (geom u).slot→Bool) (n p H dt:ℕ):
    ∃θ:Sample h→ℚ,(∀m:Col h,∑u,θ u*row (point u) m=row 1 m) ∧
      ∑u:Sample h,θ u*(PermissionExposedRun.value (query F u) (geom u) (signs u) n p H dt:ℤ)=
        (Fintype.card {z:V→Bool // Holds F z}:ℚ):=by
  obtain ⟨θ,dual,eq⟩:=integral (PermissionUniversalSoft.formula F)
  refine ⟨θ,dual,?_⟩
  simp_rw [at_point F _ _ _ used]
  rw [eq,PermissionUniversalSoft.count,Int.cast_natCast]

#print axioms quadratic
#print axioms at_point
#print axioms queries
end Paper7.PermissionExposedOriginal
