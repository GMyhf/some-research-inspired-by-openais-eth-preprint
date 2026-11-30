import T2OuterDispatchMeasured
import SharpFlowerResourcePoly

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open ETHSharpOuter.BinaryCodeParams
open SharpETH.GeneralSender.ClauseBank

def tannerBPoly (k : Nat) : ResourcePoly :=
  .times (.constant 4)
    (.power (.times (.constant (2^(ETHSharpOuter.ThinSparse.safetyExponent k+2))) (.power .len 2))
      (k-1))

def tannerMPoly (k : Nat) : ResourcePoly := .times .len (tannerBPoly k)

def tannerSlotPoly (k : Nat) : ResourcePoly :=
  .times (.times (.constant 20000) (.power (tannerBPoly k) 2))
    (.power (.plus (tannerMPoly k) (.constant 1)) 2)

def tannerTermsPoly (k : Nat) : ResourcePoly :=
  .times (.constant (2^k)) (.plus (tannerMPoly k) (tannerSlotPoly k))

def tannerRawQueryPoly (k : Nat) : ResourcePoly :=
  .plus (.plus (.times (.constant 2) .len) (.constant 2))
    (.times (.times (.constant 6) .len)
      (.plus (.times (.times (.constant 2) (tannerTermsPoly k))
        (.plus (.times (.constant 2) .len) (.constant 1))) (.constant 1)))

private theorem clog_le_simple (n : Nat) : Nat.clog 2 n≤n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.two_pow_pos n
    omega

theorem tanner_B_poly (k n : Nat) : certifiedB k n≤(tannerBPoly k).eval (n+1) := by
  unfold certifiedB occurrenceCap tannerBPoly
  simp only [ResourcePoly.eval]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (clog_le_simple n) 1) 2)) _)

theorem tanner_m_poly (k n m : Nat) (density : m≤n*certifiedB k n) :
    m≤(tannerMPoly k).eval (n+1) := by
  unfold tannerMPoly
  simp only [ResourcePoly.eval]
  exact density.trans (Nat.mul_le_mul (Nat.le_succ n) (tanner_B_poly k n))

theorem tanner_slot_poly (k n m : Nat) (density : m≤n*certifiedB k n) :
    distanceDenom m (certifiedB k n)≤(tannerSlotPoly k).eval (n+1) := by
  have l : logSize m≤(tannerMPoly k).eval (n+1)+1 :=
    Nat.add_le_add_right ((Nat.log_le_self 2 m).trans (tanner_m_poly k n m density)) 1
  unfold distanceDenom tannerSlotPoly
  simp only [ResourcePoly.eval]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tanner_B_poly k n) 2))
    (Nat.pow_le_pow_left l 2)

theorem tanner_terms_poly (k n m : Nat) (density : m≤n*certifiedB k n) :
    2^k*max m (distanceDenom m (certifiedB k n))≤(tannerTermsPoly k).eval (n+1) := by
  unfold tannerTermsPoly
  simp only [ResourcePoly.eval]
  apply Nat.mul_le_mul_left
  apply max_le
  · exact (tanner_m_poly k n m density).trans (Nat.le_add_right _ _)
  · exact (tanner_slot_poly k n m density).trans (Nat.le_add_left _ _)

/-- Replaces the byte/term factor in the high-call rate by a fixed
polynomial in the actual original number of variables. -/
theorem tanner_query_raw_poly (k n m byteLen : Nat) (density : m≤n*certifiedB k n)
    (cap : byteLen ≤ 2*n+2+(6*n)*(2*(2^k*max m (distanceDenom m (certifiedB k n)))*(2*n+1)+1)) :
    byteLen≤(tannerRawQueryPoly k).eval (n+1) := by
  have nle : n≤n+1 := Nat.le_succ n
  have reach :
      2*(2^k*max m (distanceDenom m (certifiedB k n)))*(2*n+1)+1 ≤
      2*(tannerTermsPoly k).eval (n+1)*(2*(n+1)+1)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (tanner_terms_poly k n m density))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 nle) 1)) 1
  unfold tannerRawQueryPoly
  simp only [ResourcePoly.eval]
  exact cap.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 nle) 2)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 nle) reach))

#print axioms tanner_B_poly
#print axioms tanner_m_poly
#print axioms tanner_slot_poly
#print axioms tanner_terms_poly
#print axioms tanner_query_raw_poly
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer