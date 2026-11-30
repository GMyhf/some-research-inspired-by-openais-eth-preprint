import Paper7.OrdinaryMenuLinearNamedRoot
import Paper7.OrdinaryMenuHighRecovery

/-! High complete-probe digits of the actual original signed file
recover its full assignment count. The full list is nonadaptive with
the original mesh, probe, basis rank and maximum width factors. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LinearSource
open DefinitionalCNF CNFCloning OrdinaryPermissions NativeNetwork NativeMesh NativeShadow NativeOrder
open TruncatedProbeMenu GlobalLayout.Relation Boundary.Scheduled
open scoped Classical Polynomial BigOperators
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)
  {f:Polynomial Base} (hf:f.Monic) (hd:0<f.natDegree) {ell:ℕ}
  (nodes:Points s.dim_ s.depth_→Fin (Observations.mass s.dim_ (blocks s)*(2^(s.dim_+1)-1)+1)→Coeff f ell)
  (sep:∀t,NativeProbes.Separated (nodes t))
local notation "Z₀" => signedRoot (R:=Coeff f ell) s G eq_ nodes sep
local notation "M₀" => SourceSchedule.physical s.level_
local notation "threshold₀" => M₀/16
local notation "order₀" => numericOrder hf hd ell
local notation "basis₀" => twoBasis hf hd ell
theorem high_count (he:0<ell):
    countAnswer hf hd (OrdinaryMenuHigh.filled hf hd Z₀ threshold₀
      (ProbeAccess.asked basis₀ order₀ Z₀ (Fintype.card X) threshold₀))=Nat.card (model G):=by
  refine OrdinaryMenuHigh.reconstructed_at hf hd Z₀ he _ _ (literal_origin s G eq_) ?_ ?_ ?_
  · have bound:=Fintype.card_subtype_le (fun x:X→Bool=>Holds G x)
    rw [Fintype.card_fun,Fintype.card_bool] at bound
    rw [Nat.card_eq_fintype_card]
    exact bound.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_succ_self _))
  · intro t
    have lower:=declared (R:=Coeff f ell) s G eq_ nodes sep (Fintype.card X) t
    have cut:=Nat.div_le_self M₀ 16
    omega
  · exact probe_word s G eq_ nodes sep order₀ (Fintype.card X)
theorem complete_questions (p U:ℕ) (cap:∀t:(Z₀).Point,(Z₀).index p t+1≤U):
    Fintype.card (ProbeAccess.Address (I:=Fin f.natDegree×Fin ell) Z₀ p threshold₀)≤
      (2*2^s.dim_)*(M₀*(2^(s.dim_+1)-1)+1)*(f.natDegree*ell)*U:=by
  have queries:=ProbeAccess.query_count (I:=Fin f.natDegree×Fin ell) Z₀ p threshold₀ U cap
  change _≤2^(s.dim_+1)*(Observations.mass s.dim_ (blocks s)*(2^(s.dim_+1)-1)+1)*Fintype.card (Fin f.natDegree×Fin ell)*U at queries
  simpa only [mass_eq s,Fintype.card_prod,Fintype.card_fin,pow_succ' 2 s.dim_] using queries
end Paper7.OrdinaryMenuPublic.LinearSource
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.high_count
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.complete_questions
