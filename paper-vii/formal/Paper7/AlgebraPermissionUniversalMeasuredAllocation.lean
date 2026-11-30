import Paper7.AlgebraPermissionUniversalLinearAllocation

/-! Use the measured line count as the public input to the allocation
without rewriting through the types of dependent seat data. -/
namespace Paper7.PermissionUniversalMeasuredAllocation
open SourceSeats ExposureSeats PermissionUniversalLinearSize PermissionUniversalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E V B:Type} [Fintype E] [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
  (own:E×Bool→V) (bundle:E→B) (g h:Fin 64)

theorem choose (s measured Δ:ℕ) (lines:Fintype.card (E×Bool)=measured)
    (hl:∀v,Fintype.card {e:E×Bool // own e=v}≤Δ)
    (hr:∀u,Fintype.card {e:E×Bool // bundle e.1=u}≤Δ) (degree:Δ^2≤mass (exp s measured)):
    let lm:=exp s measured
    let a:=width s measured
    let k:=a-2
    let b:=copies lm a
    ∃l:V→Word (k+2) 64,∃c:B→Word (k+2) 64,∃slots:E×Bool↪Segment k 64 b,
      (∀v,l v 0=g) ∧ (∀u,c u 0=g) ∧ (∀v,l v 1=h) ∧ (∀u,c u 1=h) ∧
      (∀e,Core (cell (seat (slots e) 0))) ∧ ∀e,cell (seat (slots e) 0)=(l (own e),c (bundle e.1)):=by
  subst measured;exact PermissionUniversalLinearAllocation.verified own bundle g h s Δ hl hr degree

#print axioms choose
end Paper7.PermissionUniversalMeasuredAllocation
