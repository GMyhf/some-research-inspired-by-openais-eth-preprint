import Paper7.QuantumCoinHorizon

/-! Almost-sure termination from one initial state forces a stopping path
from each actually reachable nonterminal state, even if the original
table contains inaccessible nonterminating components. -/
namespace Paper7.QuantumCoin
open QuantumFiniteAbsorption Filter Topology
def halts (m:Table S) (q:Bool⊕S):Prop:=∃w b,run m q w=.inl b
theorem upon (m:Table S) (q:Bool⊕S) (w z:List Bool):run m q (w++z)=run m (run m q w) z:=List.foldl_append
theorem blocked (m:Table S) (q:Bool⊕S) (t:ℕ) (no:¬halts m q):law m (fun _=>true) t q=0:=by
  induction t generalizing q with
  | zero=>cases q with | inl b=>exact False.elim (no ⟨[],b,rfl⟩) | inr s=>rfl
  | succ t ih=>
    have nx (b):¬halts m (advance m q b):=by rintro ⟨w,x,h⟩;exact no ⟨b::w,x,h⟩
    rw [law,ih _ (nx false),ih _ (nx true)];norm_num
noncomputable def survival (m:Table S) (q:Bool⊕S) (t:ℕ):ℝ:=1-law m (fun _=>true) t q
theorem above (m:Table S) (q:Bool⊕S) (t:ℕ):0≤survival m q t:=sub_nonneg.mpr (range_ _ _ _ _).2
theorem edge (m:Table S) (q:Bool⊕S) (b:Bool) (t:ℕ):survival m (advance m q b) t≤2*survival m q (t+1):=by
  have f:=above m (advance m q false) t;have g:=above m (advance m q true) t;unfold survival at f g ⊢;rw [law]
  cases b <;>linarith
theorem cylinder (m:Table S) (q:Bool⊕S) (w:List Bool) (t:ℕ):
    survival m (run m q w) t≤(2:ℝ)^w.length*survival m q (t+w.length):=by
  induction w generalizing q with
  | nil=>simp [run]
  | cons b w ih=>
    change survival m (run m (advance m q b) w) t≤_
    have bound:=mul_le_mul_of_nonneg_left (edge m q b (t+w.length)) (by positivity:0≤(2:ℝ)^w.length)
    rw [List.length_cons,pow_succ,show t+(w.length+1)=t+w.length+1 by omega,mul_assoc]
    exact (ih _).trans bound
theorem live_of_termination (m:Table S) (start:S) (done:prob m (fun _=>true) (.inr start)=1)
    (w:List Bool):halts m (run m (.inr start) w):=by
  by_contra no
  let p:=fun t=>law m (fun _=>true) (t+w.length) (.inr start)
  have converge:Tendsto p atTop (𝓝 1):=by
    rw [←done];exact (converges m (fun _=>true) (.inr start)).comp (tendsto_add_atTop_nat w.length)
  have zero:Tendsto (fun t=>(2:ℝ)^w.length*(1-p t)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)^w.length)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub converge)
  have floor_:∀t,1≤(2:ℝ)^w.length*(1-p t):=by
    intro t;have h:=cylinder m (.inr start) w t;unfold survival at h;rw [blocked _ _ t no,sub_zero] at h;exact h
  have bad:(1:ℝ)≤0:=le_of_tendsto_of_tendsto' tendsto_const_nhds zero floor_
  norm_num at bad
#print axioms live_of_termination
end Paper7.QuantumCoin
