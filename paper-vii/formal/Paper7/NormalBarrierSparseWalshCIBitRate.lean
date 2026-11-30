import Paper7.NormalBarrierSparseWalshCIPrintRate
import Paper7.NormalBarrierSparseWalshCISlotCost

/-! End-to-end tariff in the addressed-bit model. The returned clock
is a worst-case allocation of time to the measured operations, with
the same input-dependent branch decisions as the printed program.
The local tariff includes the fixed ordinary ALU machines and the
full bit-address and word-transfer charges. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.BitCost
open QuadraticVerifier TraceSlices Work BitWork Trie CircuitEncoding

def execute (t s : ℕ) (c : Circuit (Fin w)) : Job (Answer w) :=
  let r:=report t s c
  let W:=registerBits (shape t (prepare w).width c.gates)
  (r.1,r.2*tariff W)

theorem time (α : ℝ) (positive_ : 0<α) :
    ∃t:ℕ,0<t ∧ ∃K:ℝ,0<K ∧ ∃e:ℕ,∀(w s:ℕ) (c:Circuit (Fin w)),0<s →
    ((execute t s c).2:ℝ)≤K*(s:ℝ)^(1+α)*(sourceSize w c.gates:ℝ)^e := by
  obtain ⟨C,z,fee⟩:=tariff_polynomial
  obtain ⟨t,tp,K,Kp,e,fast⟩:=fast_weighted α positive_ (z+1)
  let cst:ℝ:=100*(C+1:ℕ)
  have cp:0<cst:=by dsimp [cst];positivity
  refine ⟨t,tp,cst*K,mul_pos cp Kp,e,?_⟩
  intro w s c sp
  let p:=shape t (prepare w).width c.gates
  let u:=p+1
  let run_:=(circuitExecution t s c).2
  have pword:(report t s c).2≤run_*(100*u):=printed_rate t s tp sp c
  have f:tariff (registerBits p)≤(C+1)*u^z:=(fee p).trans (Nat.mul_le_mul_right _ (by omega))
  have nat_: (execute t s c).2≤(100*(C+1))*(run_*u^(z+1)) := by
    exact (Nat.mul_le_mul pword f).trans_eq (by rw [pow_succ];ring)
  have real_:((execute t s c).2:ℝ)≤cst*((run_:ℝ)*(u:ℝ)^(z+1)):=by dsimp only [cst];exact_mod_cast nat_
  have hi:=(mul_le_mul_of_nonneg_left (fast w s c sp) cp.le)
  exact real_.trans (hi.trans_eq (by ring))

theorem original (α : ℝ) (positive_ : 0<α) :
    ∃t:ℕ,0<t ∧ ∃K:ℝ,0<K ∧ ∃e:ℕ,∀(w s:ℕ) (c:Circuit (Fin w)),0<s →
    (spectrum (predicate c)).card≤s →
    let r:=execute t s c
    (r.1.spectrum.map Prod.fst).Nodup ∧ r.1.spectrum.length≤s ∧
      (∀u z,(u,z)∈r.1.spectrum ↔ walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u) ∧
      r.1.accepted=(accepted c.eval:ℤ) ∧
      (r.2:ℝ)≤K*(s:ℝ)^(1+α)*(sourceSize w c.gates:ℝ)^e := by
  obtain ⟨t,tp,K,Kp,e,fast⟩:=time α positive_
  refine ⟨t,tp,K,Kp,e,?_⟩;intro w s c sp cap
  have eq:emit w (BitWork.original t s c).1=outputPairs t s c:=by rw [BitWork.original_eq,emit_eq];rfl
  obtain ⟨un,len,values⟩:=output_exact c t s tp sp cap
  have ans_:=(report_value t s c)
  refine ⟨?_,?_,?_,?_,fast w s c sp⟩
  · change ((report t s c).1.spectrum.map Prod.fst).Nodup
    rw [ans_];exact eq.symm ▸ un
  · change (report t s c).1.spectrum.length≤s
    rw [ans_];exact eq.symm ▸ len
  · change ∀u z,(u,z)∈(report t s c).1.spectrum ↔ _
    rw [ans_];exact eq.symm ▸ values
  · change (report t s c).1.accepted=_
    rw [ans_];exact count_eq t s tp sp c cap

end Paper7.NormalBarrier.SparseWalshCI.BitCost
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitCost.original
