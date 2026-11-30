import Paper7.NormalBarrierSparseWalshCIAcquire
import Paper7.NormalBarrierSparseWalshCIRecovery
import Paper7.NormalBarrierSparseWalshCIWidths

/-! Uniform sparse Walsh recovery from the bare Boolean circuit and
one integer cap. Both field moduli, all matrices, query tables, the
winner at each iteration, and the sparse output are computed. -/
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery Condenser Parameters Storage Decoder Trie CircuitEncoding
open scoped BigOperators

def run (t s : ℕ) (C : X w→Bool) :=
  let k:=min s (2^w)
  let bank:=parameterMatrices t 128 w k
  let raw:=rawStore C bank
  let data_:=processStore raw
  iterate (ingest data_) (fun j i=>maps bank j i) k ⟨0,Nat.two_pow_pos _⟩ (w+w+1)

theorem run_exact (t s : ℕ) (tp : 0<t) (sp : 0<s) (C : X w→Bool) (promise : (support C).card≤s) :
    read w (run t s C)=walsh C ∧ (keys (run t s C)).length≤s := by
  let k:=min s (2^w)
  let bank:=parameterMatrices t 128 w k
  have kp:0<k:=lt_min sp (Nat.two_pow_pos _)
  have kc:k≤2^w:=min_le_right ..
  obtain ⟨loss_,ld,e⟩:=public_expansion t 128 w k tp kp kc
  have good : (support C).card≤k:=le_min promise ((Finset.card_le_univ _).trans_eq (card_cube _))
  simp only [run,acquired]
  exact ⟨Decoder.sparse _ _ k loss_ ld e _ w (walsh_bound C) good,(iterate_size ..).trans (min_le_left ..)⟩

def circuitProgram (t s : ℕ) (c : Circuit (Fin w)) := run t s (extended (predicate c))

theorem circuit_program (α : ℝ) (αpos : 0<α) :
    ∃t:ℕ,0<t ∧ ∀(w s:ℕ) (c:Circuit (Fin w)),0<s →
    (TraceSlices.spectrum (predicate c)).card≤s →
    let v:=(prepare w).width
    let k:=min s (2^v)
    let out_:=circuitProgram t s c
    read v out_=target c ∧ (keys out_).length≤s ∧
      read v out_ 0/(2:ℤ)^(v-w)=(accepted c.eval:ℤ) ∧
      (bins t 128 v k*q t 128 v^2:ℝ)≤
        (8:ℝ)^(1+α)*(s:ℝ)^(1+α)*(2*(budget 128 v:ℝ))^(6*(t+1)) := by
  obtain ⟨t,tp,rate⟩:=near_linear α αpos 128
  refine ⟨t,tp,?_⟩;intro w s c sp promise
  let v:=(prepare w).width
  let k:=min s (2^v)
  obtain ⟨eq,len⟩:=run_exact t s tp sp (extended (predicate c)) ((prepared_card _).le.trans promise)
  change read v (circuitProgram t s c)=target c at eq
  have smaller : (k:ℝ)^(1+α)≤(s:ℝ)^(1+α):=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (min_le_left s (2^v))) (by positivity)
  refine ⟨eq,len,?_,?_⟩
  · rw [eq];exact zero_readout c
  · exact (rate v k (lt_min sp (Nat.two_pow_pos _)) (min_le_right ..)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left smaller (by positivity)) (by positivity))

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.circuit_program
