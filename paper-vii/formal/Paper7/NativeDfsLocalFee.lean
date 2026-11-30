import Paper7.NativeDfsStoredCreationWork
import Paper7.NativeDfsLeafRate
/-! Combined bit charge for the leaf mask loop, old packet enumerations
and original local evaluator. The evaluator's workspace is accounted for
separately from these multiplicative time factors. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open NativeDfsActive.History Storage Control

def localFactor (C c:ℕ):=stopFactor C+creationFactor C c

theorem mask_fee {m v b J T:ℕ} {D K F:ℝ} (dn:0≤D) (kn:0≤K) (fn_:0≤F)
    (mask:(m:ℝ)≤D*F+1) (old:(b:ℝ)≤(2:ℝ)^(K*F)):
    (((2^m+1)*((b+1)*J+784*(v+1)*T):ℕ):ℝ)≤
      (6*(J+784*(v+1)):ℕ)*(T+1:ℕ)*(2:ℝ)^((D+K)*F):=by
  let u:=(2:ℝ)^(D*F);let w:=(2:ℝ)^(K*F)
  have ua:1≤u:=Real.one_le_rpow (by norm_num) (mul_nonneg dn fn_)
  have wa:1≤w:=Real.one_le_rpow (by norm_num) (mul_nonneg kn fn_)
  have m_:(2:ℝ)^m+1≤3*u:=by
    have r:=(Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) mask)
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_one] at r
    change (2:ℝ)^m≤u*2 at r
    linarith only [ua,r]
  have b_:(b:ℝ)+1≤2*w:=by change (b:ℝ)≤w at old;linarith only [wa,old]
  have combine:(b+1:ℝ)*J+784*((v:ℝ)+1)*T≤2*w*(((J:ℝ)+784*(v+1))*(T+1)):=by
    have p:(b+1:ℝ)*J≤(2*w)*J:=mul_le_mul_of_nonneg_right b_ (Nat.cast_nonneg J)
    have z:784*((v:ℝ)+1)*T≤(2*w)*(784*((v:ℝ)+1)*T):=le_mul_of_one_le_left (by positivity) (by linarith only [wa])
    have h:(J:ℝ)+784*(v+1)*T≤(J+784*(v+1))*(T+1):=by
      nlinarith only [mul_nonneg (show (0:ℝ)≤J by positivity) (show (0:ℝ)≤T by positivity),show (0:ℝ)≤v by positivity]
    calc _≤2*w*J + 2*w*(784*((v:ℝ)+1)*T):=add_le_add p z
         _=2*w*(J+784*((v:ℝ)+1)*T):=by ring
         _≤_:=mul_le_mul_of_nonneg_left h (by positivity)
  push_cast
  calc ((2:ℝ)^m+1)*(((b:ℝ)+1)*J+784*(v+1)*T)≤
        3*u*(2*w*(((J:ℝ)+784*(v+1))*(T+1))):=mul_le_mul m_ combine (by positivity) (by positivity)
       _=6*((J:ℝ)+784*(v+1))*(T+1)*(2:ℝ)^((D+K)*F):=by
         rw [add_mul D K F,Real.rpow_add (by norm_num:0<(2:ℝ))];dsimp only [u,w];ring

theorem leaf_fee {C c A e:ℕ} (a:Leaf) (legal:Legal a) (rt:RootBounds a.h.g C)
    (seen:Logged C c A e a) (off:keeps (Depth.threshold C) a.r=false) (J T:ℕ):
    (((2^a.n.graph.E+1)*((a.traffic+1)*J+784*(a.n.graph.V+a.n.graph.H+1)*T):ℕ):ℝ)≤
    (6*(J+784*(a.n.graph.V+a.n.graph.H+1)):ℕ)*(T+1:ℕ)*
      (2:ℝ)^((localFactor C c:ℝ)*CircuitBlocks.fee a.h.g.s a.h.g.delta):=by
  unfold localFactor
  simp only [Nat.cast_add] at *
  simpa only [Nat.cast_add] using mask_fee (v:=a.n.graph.V+a.n.graph.H) (J:=J) (T:=T) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (CircuitBlocks.fee_nonneg ..)
    (spin_exponent a legal rt off) (traffic a seen)

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.leaf_fee
