import Paper7.DenseGridPhysicalScale

/-! The binary input length is singly exponential in the original
alphabet width, uniformly at every polynomial word precision. -/
noncomputable section
namespace Paper7.DenseGridPrice.Physical
open Filter EuclideanCuts BalancedFactors.Square
open scoped Topology

theorem file_cap (n w p b K d : ℕ) (hn : 0<n) (hD : D n≤w) (hK : K≤2^w)
    (large : 8≤2^w) (bits : p≤K*(w+1)^d) (ins : b≤p) (values : Keys n w→FinitePrecision.Word p) :
    (file n w p b values).length+1≤(2^w)^(d+9) := by
  let Q:=2^w
  have qpos : 0<Q:=Nat.two_pow_pos _
  have wq : w+1≤Q:=Nat.lt_two_pow_self
  have Dq : D n≤Q:=hD.trans (by omega)
  have nq : n≤Q:=by apply le_trans _ Dq;unfold D;nlinarith
  have prec : p≤Q^(d+1):=bits.trans ((Nat.mul_le_mul hK (Nat.pow_le_pow_left wq d)).trans_eq (by rw [pow_succ Q d,Nat.mul_comm]))
  have msmall : M n w≤2*w*D n:=by unfold M D;nlinarith
  have Mq : M n w≤Q^3:=calc
    _≤2*(w*D n):=by simpa only [Nat.mul_assoc] using msmall
    _≤Q*(Q*Q):=Nat.mul_le_mul (by change 2≤2^w;omega) (Nat.mul_le_mul (by omega) Dq)
    _=Q^3:=by ring
  have unit : 1≤Q^3:=Nat.one_le_pow _ _ qpos
  have qcube : Q≤Q^3:=by simpa only [pow_one] using Nat.pow_le_pow_right qpos (by decide : 1≤3)
  have ptr : width n w≤Q^4:=calc
    _ ≤ D n+M n w+2:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le
    _ ≤ 4*(Q^3):=by omega
    _ ≤ Q*(Q^3):=Nat.mul_le_mul_right _ (by change 4≤2^w;omega)
    _ = Q^4:=by ring
  have wires : 4*M n w*width n w≤Q^8:=calc
    _ ≤ Q*(Q^3)*Q^4:=Nat.mul_le_mul (Nat.mul_le_mul (by change 4≤2^w;omega) Mq) ptr
    _ = Q^8:=by ring
  have lookup : entries n Q*p≤Q^(d+6):=calc
    _ ≤ (D n*Q^4)*Q^(d+1):=Nat.mul_le_mul (dimensions n w hn).2.1 prec
    _ ≤ (Q*Q^4)*Q^(d+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Dq)
    _ = Q^(d+6):=by rw [show d+6=5+(d+1) by omega,pow_add];ring
  let B:=Q^(d+8)
  have pB : p≤B:=prec.trans (Nat.pow_le_pow_right qpos (by omega))
  have wB : Q≤B:=by simpa only [pow_one] using Nat.pow_le_pow_right qpos (show 1≤d+8 by omega)
  have wireB:=wires.trans (Nat.pow_le_pow_right qpos (show 8≤d+8 by omega))
  have tableB:=lookup.trans (Nat.pow_le_pow_right qpos (show d+6≤d+8 by omega))
  have nB:=nq.trans wB
  have wB':w≤B:=by omega
  have eightB:8*B≤Q^(d+9):=(Nat.mul_le_mul_right B large).trans_eq (by change Q*Q^(d+8)=Q^((d+8)+1);rw [pow_succ Q (d+8),Nat.mul_comm])
  rw [length_file]
  change n+w+p+b+4+4*M n w*width n w+entries n Q*p+1≤Q^(d+9)
  apply le_trans _ eightB
  change 4*M n w*width n w≤B at wireB
  change entries n Q*p≤B at tableB
  omega

theorem logarithmic_file (K d b : ℕ) (p : ℕ→ℕ) (poly : ∀ᶠw in atTop,p w≤K*(w+1)^d)
    (valid : ∀ᶠw in atTop,b≤p w) :
    ∀ᶠw in atTop,∀values : Keys (gridSide w) w→FinitePrecision.Word (p w),
      logDim ((file (gridSide w) w (p w) b values).length+1)≤(d+9:ℕ)*(w:ℝ) := by
  filter_upwards [parameters,poly,valid,eventually_ge_atTop (K+8)] with w params price good late
  intro values
  have wq:=Nat.lt_two_pow_self (n:=w)
  have bound:=file_cap (gridSide w) w (p w) b K d params.1 params.2.1 (by omega) (by omega) price good values
  have h:=Real.logb_le_logb_of_le (by norm_num :(1:ℝ)<2) (by positivity : (0:ℝ)<((file (gridSide w) w (p w) b values).length+1:ℕ)) (show (((file (gridSide w) w (p w) b values).length+1:ℕ):ℝ)≤((2:ℝ)^w)^(d+9) by exact_mod_cast bound)
  simpa only [logDim,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using h

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.file_cap
#print axioms Paper7.DenseGridPrice.Physical.logarithmic_file
