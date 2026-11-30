import T2OuterDispatchBasisChargeEnvelope

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace SharpETH.GeneralSender.ClauseBank

def t2InnerRatePoly (r : ActualTannerInnerBudget) (z : Nat) : Nat :=
  r.A*(z+1)^r.a+r.K*(z+z+1)^r.h+r.L*(z+1)^r.b+
      116*(z+1)+28*T2TannerEnvelopeInnerPoint r z+2

def t2OuterRatePoly (r : ActualTannerSearchBudget) (z : Nat) : Nat :=
  let prep := r.A*(z+1)^r.a
  let sigma := 6*z+4+z+4
  let fixed := r.K*(z+z+1)^r.h
  let setup := r.X*(z+1)^r.x
  let each := r.C*(sigma+4)^r.e
  let retire := r.Y*(z+1)^r.y
  setup+fixed+retire+2+116*(sigma+1)+
    28*(each+(prep+2+r.L*2^r.b+t2InnerRatePoly r.core z))

theorem t2_tanner_inner_rate_majorized (r : ActualTannerInnerBudget) (z i : Nat) :
    T2TannerEnvelopeInnerClock r z i ≤ (i+1)*t2InnerRatePoly r z ∧
      T2TannerEnvelopeInnerSpace r z ≤ t2InnerRatePoly r z := by
  let a := r.A*(z+1)^r.a
  let b := r.K*(z+z+1)^r.h
  let c := r.L*(z+1)^r.b
  let d := 116*(z+1)
  let e := T2TannerEnvelopeInnerPoint r z
  change a+1+(b+i*(d+28*e)+1+c)≤ (i+1)*(a+b+c+d+28*e+2) ∧
    max a (max (max b (d+16*e)) c)≤ a+b+c+d+28*e+2
  constructor
  · have n : i*(d+28*e) ≤ i*(a+b+c+d+28*e+2) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · simp only [max_le_iff]
    omega

theorem t2_tanner_outer_rate_majorized (r : ActualTannerSearchBudget) (z o i : Nat) :
    T2TannerEnvelopeClock r z o i ≤ (o+1)*(i+1)*t2OuterRatePoly r z ∧
      T2TannerEnvelopeSpace r z ≤ t2OuterRatePoly r z := by
  let p := r.A*(z+1)^r.a
  let w := r.L*2^r.b
  let σ := 6*z+4+z+4
  let f := r.K*(z+z+1)^r.h
  let x := r.X*(z+1)^r.x
  let e := r.C*(σ+4)^r.e
  let y := r.Y*(z+1)^r.y
  let a := t2InnerRatePoly r.core z
  let g := 116*(σ+1)
  let c := T2TannerEnvelopeInnerClock r.core z i
  let s := T2TannerEnvelopeInnerSpace r.core z
  have inner_ := t2_tanner_inner_rate_majorized r.core z i
  have hC : c≤ (i+1)*a := inner_.1
  have hS : s≤ a := inner_.2
  let P := x+f+y+2+g+28*(e+(p+2+w+a))
  change x+1+f+o*(g+28*(e+(p+1+c+1+w)))+1+y≤ (o+1)*(i+1)*P ∧
    max (max x (max f (g+16*(e+max (max p s) w)))) y≤ P
  constructor
  · have j : 1≤ i+1 := Nat.succ_le_succ (Nat.zero_le _)
    have sj : x+f+y+2≤ (i+1)*P :=
      (show x+f+y+2≤ P by dsimp [P]; omega).trans
        (by simpa using Nat.mul_le_mul_right P j)
    have m : g+28*(e+(p+1+c+1+w))≤ (i+1)*P := by
      have h : g+28*(e+(p+1+c+1+w)) ≤ (g+28*(e+(p+2+w)))+28*((i+1)*a) := by omega
      refine h.trans ?_
      have lead : g+28*(e+(p+2+w))≤ (i+1)*(g+28*(e+(p+2+w))) := by
        simp
      have product : (i+1)*(g+28*(e+(p+2+w)))+28*((i+1)*a)
          = (i+1)*(g+28*(e+(p+2+w+a))) := by ring
      calc
        _ ≤ (i+1)*(g+28*(e+(p+2+w)))+28*((i+1)*a) := Nat.add_le_add_right lead _
        _ = (i+1)*(g+28*(e+(p+2+w+a))) := product
        _ ≤ (i+1)*P := Nat.mul_le_mul_left _ (by dsimp [P]; omega)
    have om := Nat.mul_le_mul_left o m
    rw [mul_assoc,Nat.add_mul,Nat.one_mul]
    omega
  · have j : max (max p s) w≤ p+a+w := by
      simp only [max_le_iff]; omega
    change _ ≤ x+f+y+2+g+28*(e+(p+2+w+a))
    simp only [max_le_iff]
    omega

#print axioms t2_tanner_inner_rate_majorized
#print axioms t2_tanner_outer_rate_majorized
end SharpETH.GeneralSender.ClauseBank
