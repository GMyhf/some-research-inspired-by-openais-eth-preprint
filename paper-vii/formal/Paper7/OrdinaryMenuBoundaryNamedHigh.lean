import Paper7.OrdinaryMenuBoundaryNamedRoot
import Paper7.OrdinaryMenuHighRecovery

/-! Every old assignment is recovered by the actual positive-only
padded formula's full declared probes using exactly the digits from
the prescribed boundary threshold upwards. The number of questions is
bounded by the original four factors on these same physical reads. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open DefinitionalCNF CNFCloning OrdinaryPermissions NativeNetwork NativePackets NativeMesh NativeShadow NativeOrder
open TruncatedProbeMenu GlobalLayout.Relation
open scoped Classical Polynomial BigOperators
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X) (G:CNF X) (eq_:incidences s.F=incidences G)
  {f:Polynomial Base} (hf:f.Monic) (hd:0<f.natDegree) {ell:ℕ}
  (nodes:Points s.dim_ s.depth_→Fin (NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)→Coeff f ell)
  (sep:∀t,NativeProbes.Separated (nodes t))
local notation "Z₀" => s.certifiedFile (R:=Coeff f ell) G eq_ nodes sep
local notation "M₀" => SourceSchedule.physical s.level_
local notation "threshold₀" => M₀/(4*2^s.dim_)
local notation "order₀" => numericOrder hf hd ell
local notation "basis₀" => twoBasis hf hd ell

theorem high_count (he:0<ell):
    countAnswer hf hd (OrdinaryMenuHigh.filled hf hd Z₀ threshold₀
      (ProbeAccess.asked basis₀ order₀ Z₀ (Fintype.card X) threshold₀))=Nat.card (model G):=by
  refine OrdinaryMenuHigh.reconstructed_at hf hd Z₀ he _ _ (s.exact_contraction G eq_) ?_ ?_ ?_
  · have bound:=Fintype.card_subtype_le (fun x:X→Bool=>Holds G x)
    rw [Fintype.card_fun,Fintype.card_bool] at bound
    rw [Nat.card_eq_fintype_card]
    exact bound.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_succ_self _))
  · intro t
    have lower:=s.actual_width (R:=Coeff f ell) G eq_ nodes sep (Fintype.card X) t
    have cut:=Nat.div_le_self M₀ (4*2^s.dim_)
    omega
  · exact s.probe_word G eq_ nodes sep order₀ (Fintype.card X)

theorem complete_question_bound (p U:ℕ) (cap:∀t:(Z₀).Point,(Z₀).index p t+1≤U):
    Fintype.card (ProbeAccess.Address (I:=Fin f.natDegree×Fin ell) Z₀ p threshold₀)≤
      (2*2^s.dim_)*(M₀*(2^(s.dim_+1)-1)+1)*(f.natDegree*ell)*U:=by
  have queries:=ProbeAccess.query_count (I:=Fin f.natDegree×Fin ell) Z₀ p threshold₀ U cap
  change _≤2^(s.dim_+1)*(NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)*Fintype.card (Fin f.natDegree×Fin ell)*U at queries
  simpa only [s.packed_mass,Fintype.card_prod,Fintype.card_fin,pow_succ' 2 s.dim_] using queries
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.high_count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.complete_question_bound
