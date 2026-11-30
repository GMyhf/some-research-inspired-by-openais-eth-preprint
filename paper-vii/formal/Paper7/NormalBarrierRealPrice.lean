import Paper7.NormalBarrierTimedComposition
import Paper7.NormalBarrierD1Budget

/-! A rounded natural clock implies the displayed real D1 time bound,
with one uniform polynomial and the actual ordinary return trace. -/
noncomputable section
namespace Paper7.NormalBarrier.D1Budget
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem real_price {α:Type} {src out:α→Word} {T s δ:α→ℕ} (K:ℕ)
    (given:DensePacketRing.Timed src out (fun a=>(T a+1)*rounded K (s a) (δ a))) :
    ∃M:Decider,∃o:Fin M.k,∃A d:ℕ,∀a,∃t:ℕ,
      (t:ℝ)≤(A:ℝ)*((src a).length+1)^d*((T a:ℝ)+1)*Rate.gain K (s a) (δ a) ∧
      FileCall.Returns M o (Fields.word (src a)) (Fields.word (out a)) t (A*((src a).length+1)^d) := by
  obtain ⟨M,o,A,d,run_⟩:=given
  refine ⟨M,o,2*A,d,fun a=>?_⟩
  obtain ⟨t,small,ret⟩:=run_ a
  refine ⟨t,?_,space_mono ret (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left A (by decide : 0<2)))⟩
  calc
    (t:ℝ)≤((T a:ℝ)+1)*(rounded K (s a) (δ a):ℝ)*((A:ℝ)*((src a).length+1)^d):=by exact_mod_cast small
    _≤((T a:ℝ)+1)*(2*Rate.gain K (s a) (δ a))*((A:ℝ)*((src a).length+1)^d):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (real_bound K (s a) (δ a)) (by positivity)) (by positivity)
    _=((2*A:ℕ):ℝ)*((src a).length+1)^d*((T a:ℝ)+1)*Rate.gain K (s a) (δ a):=by push_cast;ring

end Paper7.NormalBarrier.D1Budget
#print axioms Paper7.NormalBarrier.D1Budget.real_price
