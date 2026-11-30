import Paper7.NormalBarrierSparseWalshCIExact
import Paper7.NormalBarrierSparseWalshCICondenserConstruction
import Paper7.NormalBarrierSparseWalshCICondenserRate
import Paper7.NormalBarrierSparseWalshCICircuit

/-! Original circuit, public sparsity bound and arbitrary fixed
positive real tradeoff. The exact spectral trie is the output of the
measured decoder, including widths zero and odd. The size estimate is
for the actual chosen measurement grid including two seed loops. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery Condenser Parameters Decoder Storage Trie Finset CircuitEncoding
open scoped BigOperators Classical

theorem circuit_recovery (α : ℝ) (αpos : 0<α) :
    ∃t:ℕ,0<t ∧ ∀(w s:ℕ) (c:Circuit (Fin w)),0<s →
    (TraceSlices.spectrum (predicate c)).card≤s →
    let v:=(prepare w).width
    let k:=min s (2^v)
    let D:=q t 128 v
    let B:=m t 128 v k*d t 128 v
    ∃(H : Fin D→(X v→ₗ[F]X B)) (base : Fin D),
      let output:=Decoder.recover (extended (predicate c)) H k base
      read v output=target c ∧ (keys output).length≤s ∧
      read v output 0/(2:ℤ)^(v-w)=(accepted c.eval:ℤ) ∧
      (2^B*D^2:ℝ)≤(8:ℝ)^(1+α)*(s:ℝ)^(1+α)*(2*(budget 128 v:ℝ))^(6*(t+1)) := by
  obtain ⟨t,tp,rate⟩:=near_linear α αpos 128
  refine ⟨t,tp,?_⟩
  intro w s c sp promise
  let v:=(prepare w).width
  let k:=min s (2^v)
  let D:=q t 128 v
  let B:=m t 128 v k*d t 128 v
  have kp:0<k:=lt_min sp (Nat.two_pow_pos _)
  have kc:k≤2^v:=min_le_right .. 
  obtain ⟨H,loss_,ld,expansion⟩:=choose_family t 128 v k tp kp kc
  let base:Fin D:=⟨0,Nat.two_pow_pos _⟩
  have enough : (SparseWalshCI.support (extended (predicate c))).card≤k := by
    apply le_min ((prepared_card _).le.trans promise)
    exact (card_le_univ _).trans_eq (card_cube _)
  obtain ⟨identity,length_⟩:=recover_exact base H k loss_ ld expansion (extended (predicate c)) enough
  have scale : (2^B*D^2:ℝ)=(bins t 128 v k:ℝ)*(q t 128 v:ℝ)^2 := by
    dsimp [B,D,bins];rw [Nat.mul_comm (m t 128 v k)];push_cast;rfl
  have smaller : (k:ℝ)^(1+α)≤(s:ℝ)^(1+α):=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (min_le_left s (2^v))) (by positivity)
  refine ⟨H,base,identity,length_.trans (min_le_left ..),?_,?_⟩
  · rw [identity];exact zero_readout c
  · rw [scale]
    exact (rate v k kp kc).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left smaller (by positivity)) (by positivity))

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.circuit_recovery
