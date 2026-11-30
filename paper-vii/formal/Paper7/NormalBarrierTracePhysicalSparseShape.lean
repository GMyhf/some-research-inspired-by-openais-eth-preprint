import Paper7.NormalBarrierTracePhysicalHiddenDegree
import Paper7.NormalBarrierSparseBudgetSource
import Mathlib.Analysis.SpecificLimits.Normed
/-! A spectral bound is received as a binary word. Its useful bit length
is capped by the cube dimension before the repeated field scans. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier TraceSlices WordSimulation.MultiTape CounterCode.Stmt.Emitter
def bits (s:ℕ):=SparseBudget.bits s
def digits (s:ℕ):=Nat.log 2 s+1
def cap (s w:ℕ):=min (digits s) (w+1)
def effective (s w:ℕ):=min s (2^w)
theorem cap_pos (s w:ℕ):0<cap s w:=lt_min (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
theorem cap_room (s w:ℕ):effective s w<2^(cap s w):=by
  by_cases h:digits s≤w+1
  · rw [cap,min_eq_left h]
    exact (min_le_left ..).trans_lt (Nat.lt_pow_succ_log_self (by decide:1<2) s)
  · rw [cap,min_eq_right (le_of_not_ge h)]
    exact (min_le_right ..).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
theorem cap_bound (s w:ℕ):2^(cap s w)≤2*(s+1):=by
  have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show cap s w≤digits s from min_le_left ..)
  apply a.trans;rw [digits,pow_succ]
  by_cases z:s=0
  · subst s;simp
  · have h:=Nat.pow_log_le_self 2 z;omega
theorem width_bound (s w:ℕ):2^(FieldSize.hidden (cap s w) w)≤8*(w+1)*(s+1):=calc
  _≤4*(w+1)*2^(cap s w):=FieldSize.field_bound .. 
  _≤4*(w+1)*(2*(s+1)):=Nat.mul_le_mul_left _ (cap_bound ..)
  _=_:=by ring
theorem sufficient (s w:ℕ):2*(effective s w*(w-1))<2^(FieldSize.hidden (cap s w) w):=by
  have h:effective s w≤2^(cap s w)-1:=by have z:=cap_room s w;omega
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)).trans_lt ((FieldSize.exact _ _ _).mp le_rfl).2

theorem minimum {α:Type} (src:α→Word) (a b:α→ℕ) (one:Prints src (fun x=>tally (a x))) (two:Prints src (fun x=>tally (b x))):
    Prints src (fun x=>tally (min (a x) (b x))):=by
  let T:Term 2:=(Term.var 0).minus ((Term.var 0).minus (.var 1))
  apply (FieldSize.combine src a b one two T).congr;intro x;apply congrArg tally
  change a x-(a x-b x)=min (a x) (b x);omega
theorem prepared {α:Type} (src:α→Word) (w s:α→ℕ) (width:Prints src (fun x=>tally (w x))) (parameter:Prints src (fun x=>bits (s x))):
    Prints src (fun x=>tally (cap (s x) (w x))):=by
  have size_:Prints src (fun x=>tally (digits (s x))):=parameter.length_.congr (fun x=>congrArg tally (SparseBudget.marks (s x)))
  exact minimum src _ _ size_ width.successor

theorem pow_envelope (e:ℕ):∃A:ℕ,∀n:ℕ,n^e≤A*2^n:=by
  have small:= (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) e (by norm_num:1<(2:ℝ))).bound (by norm_num:0<(1:ℝ))
  obtain ⟨N,after_⟩:=Filter.eventually_atTop.1 small
  refine ⟨N^e+1,?_⟩;intro n
  by_cases late:N≤n
  · have real_:=after_ n late
    simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n),abs_of_pos (by norm_num:0<(2:ℝ)),one_mul] at real_
    have nat_:n^e≤2^n:=by exact_mod_cast real_
    exact nat_.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  · have small_:n^e≤N^e:=Nat.pow_le_pow_left (by omega) e
    exact small_.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
theorem digits_fee (e:ℕ):∃A:ℕ,∀s:ℕ,(digits s+1)^e≤A*(s+1):=by
  obtain ⟨A,bound⟩:=pow_envelope e;refine ⟨4*A,?_⟩;intro s
  have t:2^((digits s)+1)≤4*(s+1):=by
    rw [digits,pow_succ,pow_succ]
    by_cases h:s=0
    · subst s;simp
    · have z:=Nat.pow_log_le_self 2 h;omega
  exact (bound (digits s+1)).trans ((Nat.mul_le_mul_left A t).trans_eq (by ring))
end Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.sufficient
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.prepared
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.digits_fee

