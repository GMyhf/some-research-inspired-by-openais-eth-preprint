import Paper7.DenseCheckerboardTicket
import Paper7.ReductionPowerBudgets

/-! The subexponential packet factor fits in a single copy of the
literal checkerboard entry bank, uniformly in every issued address. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open Physical Filter NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
set_option exponentiation.threshold 1500
open scoped Topology
def packetWidth (w:ℕ):=2^NativePrinted.exponent (scale w/(4*w)).log2 0
theorem base_exponent (C:ℕ):∀ᶠ w:ℕ in atTop,
    2^(packetWidth w*((C+92)*((scale w).log2+1)))≤2^(2*w):=by
  have pk:∀ᶠ w:ℕ in atTop,(packetWidth w)^1000≤scale w:=active_root.mono (fun _ h=>h.2.2)
  have limit:=DenseRootPacketStream.explicit_absorption scale packetWidth (fun w=>2^(2*w)) 3
    (2*((C:ℝ)+92)) (parameters.mono (fun _ h=>h.2.2.2.1))
    (parameters.mono (fun _ h=>h.2.2.2.2)) pk (Eventually.of_forall (fun _=>le_rfl))
  filter_upwards [limit,vertices_grow 2] with w fit more
  let s:=scale w;let L:=packetWidth w
  have positive:2≤s:=more.trans (Nat.le_add_right ..)
  have log0:Real.log (2:ℝ)≤Real.log (s:ℝ):=Real.log_le_log (by norm_num) (by exact_mod_cast positive)
  have pow_: ((2:ℝ)^s.log2)≤s:=by exact_mod_cast Nat.log2_self_le (by omega:s≠0)
  have log:=(Real.log_le_log (by positivity) pow_)
  rw [Real.log_pow] at log
  have ext_:((L*((C+92)*(s.log2+1)):ℕ):ℝ)*Real.log 2≤(2*((C:ℝ)+92))*((L:ℝ)*Real.log s):=by
    push_cast;have h:=mul_le_mul_of_nonneg_left (add_le_add log log0) (show 0≤(L:ℝ)*((C:ℝ)+92) by positivity)
    nlinarith only [h]
  have out_:((2:ℝ)^(L*((C+92)*(s.log2+1))))≤Real.exp ((2*((C:ℝ)+92))*((L:ℝ)*Real.log s)):=by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp;rw [Real.log_pow,Real.log_exp];exact ext_
  exact_mod_cast out_.trans fit
theorem timed_poly {α:Type} {src out:α→Files.Word} {gas:α→ℕ} (run:DensePacketRing.Timed src out gas)
    (fit:∀x,gas x≤(src x).length+1):Computes src out:=by
  obtain ⟨M,o,A,e,done_⟩:=run
  refine ⟨M,o,A,e+1,?_⟩;intro x
  obtain ⟨t,h,work⟩:=done_ x
  let n:=(src x).length+1
  have inc:A*n^e≤A*n^(e+1):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have time:gas x*(A*n^e)≤A*n^(e+1):=(Nat.mul_le_mul_right _ (fit x)).trans_eq (by rw [pow_succ];ring)
  exact ⟨t,h.trans time,space_mono work inc⟩
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.base_exponent
#print axioms Paper7.DenseGridPrice.Indexed.timed_poly
