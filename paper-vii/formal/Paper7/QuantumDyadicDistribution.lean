import Paper7.QuantumDyadicTrial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-! Finite fair-word counts squeeze the eventual probability to the
requested algebraic ratio. Early answers persist on both child cylinders. -/
namespace Paper7.QuantumDyadic
open QuantumSurd Filter Topology
def extendIndex (j:ℕ) (w:List Bool):ℕ:=w.foldl (fun i b=>2*i+b.toNat) j
theorem child (p a:Pair) (t j:ℕ) (pos:0<value p) (b:Bool):
    (cell p a t j=.zero→cell p a (t+1) (2*j+b.toNat)=.zero) ∧
    (cell p a t j=.one→cell p a (t+1) (2*j+b.toNat)=.one):=by
  rw [zeros _ _ _ _ pos,zeros _ _ _ _ pos,ones _ _ _ _ pos,ones _ _ _ _ pos]
  cases b <;>simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,pow_succ]
    <;>constructor <;>intro h <;>linarith
theorem descendants (p a:Pair) (t j:ℕ) (pos:0<value p) (bs:List Bool) (k:Decision) (done:k≠.more)
    (start:cell p a t j=k):cell p a (t+bs.length) (extendIndex j bs)=k:=by
  induction bs generalizing t j with
  | nil=>exact start
  | cons b bs ih=>
    have h:cell p a (t+1) (2*j+b.toNat)=k:=by cases k with | zero=>exact (child _ _ _ _ pos b).1 start | one=>exact (child _ _ _ _ pos b).2 start | more=>exact False.elim (done rfl)
    rw [List.length_cons,show t+(bs.length+1)=t+1+bs.length by omega];exact ih _ _ h
theorem same (p a:Pair) (t j:ℕ) (pos:0<value p) (bs:List Bool):
    walk p a t j bs=cell p a (t+bs.length) (extendIndex j bs):=by
  induction bs generalizing t j with
  | nil=>rfl
  | cons b bs ih=>
    rw [walk];cases h:cell p a t j with
    | zero=>exact (descendants _ _ _ _ pos (b::bs) _ (by decide) h).symm
    | one=>exact (descendants _ _ _ _ pos (b::bs) _ (by decide) h).symm
    | more=>rw [List.length_cons,show t+(bs.length+1)=t+1+bs.length by omega];exact ih _ _
def mass (p a:Pair) (t:ℕ):ℕ:=((Finset.range (2^t)).filter (fun j=>cell p a t j=.zero)).card
theorem counted (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p) (t:ℕ):
    mass p a t=⌊2^t*(value a/value p)⌋₊:=by
  let q:=value a/value p;let u:ℝ:=2^t*q
  have Q:0≤q:=div_nonneg lo pos.le
  have unit:q≤1:=(div_le_one pos).mpr hi
  have U:0≤u:=mul_nonneg (by positivity) Q
  have cap:⌊u⌋₊≤2^t:=by apply Nat.floor_le_of_le;exact (mul_le_mul_of_nonneg_left unit (by positivity:0≤(2:ℝ)^t)).trans_eq (by simp)
  have sets:(Finset.range (2^t)).filter (fun j=>cell p a t j=.zero)=Finset.range ⌊u⌋₊:=by
    ext j;simp only [Finset.mem_filter,Finset.mem_range,zeros _ _ _ _ pos]
    change j<2^t ∧ (j:ℝ)+1≤u ↔ j<⌊u⌋₊
    have ord: (j:ℝ)+1≤u ↔ j+1≤⌊u⌋₊:=by rw [Nat.le_floor_iff U];push_cast;rfl
    rw [ord];omega
  rw [mass,sets,Finset.card_range]
noncomputable def ratio (p a:Pair) (t:ℕ):ℝ:=(mass p a t:ℝ)/2^t
theorem error (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p) (t:ℕ):
    0≤value a/value p-ratio p a t ∧ value a/value p-ratio p a t≤(1/2:ℝ)^t:=by
  let q:=value a/value p;let u:ℝ:=2^t*q
  have nonneg:0≤u:=mul_nonneg (by positivity) (div_nonneg lo pos.le)
  have A:=Nat.floor_le nonneg;have B:=Nat.lt_floor_add_one u
  have pow:0<(2:ℝ)^t:=by positivity
  rw [ratio,counted _ _ pos lo hi,one_div,inv_pow]
  change 0≤q-⌊u⌋₊/2^t ∧ q-⌊u⌋₊/2^t≤((2:ℝ)^t)⁻¹
  constructor
  · apply sub_nonneg.mpr;apply (div_le_iff₀ pow).mpr;exact A.trans_eq (mul_comm _ _)
  · rw [←one_div,sub_le_iff_le_add,←add_div,le_div_iff₀ pow,mul_comm];exact B.le.trans_eq (add_comm _ _)
theorem limit (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p):
    Tendsto (ratio p a) atTop (𝓝 (value a/value p)):=by
  let q:=value a/value p
  have E:Tendsto (fun t=>q-ratio p a t) atTop (𝓝 0):=squeeze_zero (fun t=>(error _ _ pos lo hi t).1)
    (fun t=>(error _ _ pos lo hi t).2) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa [q] using (tendsto_const_nhds (x:=q)).sub E
#print axioms limit
#print axioms same
end Paper7.QuantumDyadic
