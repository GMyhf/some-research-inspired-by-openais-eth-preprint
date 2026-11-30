import Paper7.QuantumSamplerOriginalRate

/-! The compressed-graph sampler's measured bill has a single
polynomial prefactor in the original file length. Both expectations
use the same ordinary controller and its real unbounded fair runs. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay QuantumPrimeRoot NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
open scoped Classical
def gateCoefficient (K C e:ℕ):ℝ:=28*(C:ℝ)*(⌈Rate.gain K 4 4⌉₊+2:ℕ)*(2:ℝ)^e
theorem polynomial_factor (K C e:ℕ) (z:CircuitInput):
    ((z.n*28*(toll K (doubles z.gs)*(C*(rawSize z.original+1)^e)):ℕ):ℝ)≤
      gateCoefficient K C e*((z.file.length:ℝ)+1)^(e+1)*Rate.gain (12*K) (doubles z.gs) 1:=by
  let L:=z.file.length;let g:=doubles z.gs;let Q:=Rate.gain (12*K) g 1
  let α:ℝ:=(⌈Rate.gain K 4 4⌉₊+2:ℕ)
  obtain ⟨nw,raw⟩:=source_sizes z
  have N:(z.n:ℝ)≤(L:ℝ)+1:=by exact_mod_cast nw.trans (Nat.le_succ _)
  have raw_:(rawSize z.original:ℝ)+1≤2*((L:ℝ)+1):=by
    rw [raw,Nat.cast_add];have eq:(z.n:ℝ)≤L:=by exact_mod_cast nw
    dsimp only [L] at *;linarith
  have h:((rawSize z.original:ℝ)+1)^e≤(2:ℝ)^e*((L:ℝ)+1)^e:=(pow_le_pow_left₀ (by positivity) raw_ e).trans_eq (mul_pow ..)
  have t:(toll K g:ℝ)≤α*Q:=toll_bound ..
  have n:0≤Q:=zero_le_one.trans (Rate.gain_one ..)
  have prod:=mul_le_mul (mul_le_mul N t (Nat.cast_nonneg _) (by positivity)) h (by positivity) (by dsimp only [α];positivity)
  push_cast
  calc (z.n:ℝ)*28*((toll K g:ℝ)*((C:ℝ)*((rawSize z.original:ℝ)+1)^e))=
        (28*(C:ℝ))*((z.n:ℝ)*(toll K g:ℝ)*((rawSize z.original:ℝ)+1)^e):=by ring
       _≤(28*(C:ℝ))*(((L:ℝ)+1)*(α*Q)*((2:ℝ)^e*((L:ℝ)+1)^e)):=mul_le_mul_of_nonneg_left prod (by positivity)
       _=gateCoefficient K C e*((z.file.length:ℝ)+1)^(e+1)*Rate.gain (12*K) (doubles z.gs) 1:=by
         unfold gateCoefficient;dsimp only [L,α,Q,g];rw [pow_succ];ring
theorem original_rate:∃D:Decider,∃o:Fin D.k,∃K:ℕ,∃A:ℝ,∃e:ℕ,0≤A ∧ ∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀y:Bits z.n,Tendsto (fun k=>avg k (fun w=>gains D o (originalState D o z) w (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y)))) ∧
    expected true D o z≤A*((z.file.length:ℝ)+1)^e*Rate.gain K (doubles z.gs) 1 ∧
    expected false D o z≤A*((z.file.length:ℝ)+1)^e:=by
  obtain ⟨D,o,C,c,K,J,d,pos,done_⟩:=actual_mean
  let a:=gateCoefficient K C c
  have ap:0≤a:=by unfold a gateCoefficient;positivity
  refine ⟨D,o,12*K,a+J,max (c+1) d,add_nonneg ap pos,?_⟩;intro z
  obtain ⟨h,born,time,space⟩:=done_ z
  let r:ℝ:=(z.file.length:ℝ)+1;let Q:=Rate.gain (12*K) (doubles z.gs) 1
  have r1:1≤r:=by dsimp [r];linarith [Nat.cast_nonneg (α:=ℝ) z.file.length]
  have q1:1≤Q:=Rate.gain_one ..
  let p:=r^(max (c+1) d)
  have left:r^(c+1)≤p:=pow_le_pow_right₀ r1 (le_max_left ..)
  have right:r^d≤p:=pow_le_pow_right₀ r1 (le_max_right ..)
  have l:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left left ap) (zero_le_one.trans q1)
  have rr:J*r^d≤J*p:=mul_le_mul_of_nonneg_left right pos
  have pt:0≤p:=pow_nonneg (zero_le_one.trans r1) _
  have rq:J*p≤J*p*Q:=le_mul_of_one_le_right (mul_nonneg pos pt) q1
  refine ⟨h,born,?_,?_⟩
  · have sum_:=add_le_add ((polynomial_factor K C c z).trans l) (rr.trans rq)
    refine (time.trans sum_).trans_eq ?_;change a*p*Q+J*p*Q=(a+J)*p*Q;ring
  · exact (space.trans rr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap) pt)
#print axioms original_rate
end Paper7.QuantumSamplingBranch
end
