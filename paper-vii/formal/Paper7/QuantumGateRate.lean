import Paper7.QuantumSamplerNodeCharges
import Paper7.NativeDfsOriginalRate
import Paper7.QuantumPrimeHistoryGraph

/-! The sharp contraction exponent on the actual ket and doubled edge
files is bounded using the number of two-wire gates. Unary segments
affect the polynomial file factor, also when there are no two-wire
gates and the quantum graph has no edges. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumGates QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest QuantumSamplingBranch
open NativeDfsActive
theorem edge_sandwich (s:Bool) (i:Source):4*doubles i.gs≤edges s i ∧ edges s i≤12*doubles i.gs:=by
  cases s with
  | false=>change 4*doubles i.gs≤4*stages i.gs ∧ 4*stages i.gs≤12*doubles i.gs;rw [stages_eq];omega
  | true=>refine ⟨?_,edge_count i⟩
          change 4*doubles i.gs≤4*stages i.gs+4*stages i.gs+(opens i.gs i.J+opens i.gs i.J)
          rw [stages_eq];omega
theorem gate_fee {G E:ℕ} (pos:0<G) (low:4*G≤E) (high:E≤12*G):
    CircuitBlocks.fee (max 4 E) 4≤12*CircuitBlocks.fee G 1:=by
  have hi:4≤E:=by omega
  rw [max_eq_right hi]
  have ep:E≠0:=by omega
  simp only [CircuitBlocks.fee,if_neg ep,if_neg (Nat.ne_of_gt pos),Nat.cast_ofNat,Nat.cast_one,div_one]
  have less:(2:ℝ)+G≤2+(E:ℝ)/4:=by
    have l:(4:ℝ)*G≤E:=by exact_mod_cast low
    linarith
  have log_:=Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity) less
  have nr:0<Real.sqrt (Real.logb 2 (2+(G:ℝ))):=Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by have:0≤(G:ℝ):=Nat.cast_nonneg _;linarith))
  calc (E:ℝ)/_= (E:ℝ)/Real.sqrt (Real.logb 2 (2+(E:ℝ)/4)):=rfl
       _≤(E:ℝ)/Real.sqrt (Real.logb 2 (2+(G:ℝ))):=div_le_div_of_nonneg_left (Nat.cast_nonneg _) nr (Real.sqrt_le_sqrt log_)
       _≤(12*(G:ℝ))/Real.sqrt (Real.logb 2 (2+(G:ℝ))):=div_le_div_of_nonneg_right (by exact_mod_cast high) nr.le
       _=12*((G:ℝ)/Real.sqrt (Real.logb 2 (2+(G:ℝ)))):=by ring
def toll (K G:ℕ):ℕ:=⌈Rate.gain K 4 4⌉₊+⌈Rate.gain (12*K) G 1⌉₊
theorem toll_positive (K G:ℕ):0<toll K G:=by
  have h:0<⌈Rate.gain K 4 4⌉₊:=Nat.ceil_pos.mpr (zero_lt_one.trans_le (Rate.gain_one ..))
  unfold toll;omega
theorem gate_gain (K:ℕ) (s:Bool) (i:Source):Rate.gain K (max 4 (edges s i)) 4≤(toll K (doubles i.gs):ℝ):=by
  let G:=doubles i.gs;let E:=edges s i
  obtain ⟨low,high⟩:=edge_sandwich s i
  change Rate.gain K (max 4 E) 4≤(toll K G:ℝ)
  change 4*G≤E at low;change E≤12*G at high
  by_cases zero:G=0
  · have e:E=0:=by omega
    rw [e,Nat.max_zero];exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  · have rate:=gate_fee (Nat.pos_of_ne_zero zero) low high
    have bound:Rate.gain K (max 4 E) 4≤Rate.gain (12*K) G 1:=by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ));push_cast
      have h:=mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg K:0≤(K:ℝ));linarith
    exact bound.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..)))
theorem toll_bound (K G:ℕ):(toll K G:ℝ)≤(⌈Rate.gain K 4 4⌉₊+2:ℕ)*Rate.gain (12*K) G 1:=by
  let a:=⌈Rate.gain K 4 4⌉₊;let b:=Rate.gain (12*K) G 1
  have one:1≤b:=Rate.gain_one ..
  have c:((⌈b⌉₊:ℕ):ℝ)≤b+1:=(Nat.ceil_lt_add_one (zero_le_one.trans one)).le
  change ((a+⌈b⌉₊:ℕ):ℝ)≤((a+2:ℕ):ℝ)*b
  push_cast;nlinarith only [c,one,mul_nonneg (Nat.cast_nonneg a:0≤(a:ℝ)) (sub_nonneg.mpr one)]
#print axioms gate_gain
#print axioms toll_bound
end Paper7.QuantumPrimeRoot
end
