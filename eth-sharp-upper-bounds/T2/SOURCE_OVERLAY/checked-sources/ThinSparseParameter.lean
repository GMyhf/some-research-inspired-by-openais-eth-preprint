import ThinSparseExponent

/-! A fully explicit successful power-of-two choice for a dyadic
sparsification price sigma = 2^-t. The fixed-k constant may be large;
the variable part of M is at most a constant times 2^t(t+1). -/

namespace ETHSharpOuter.ThinSparse
open Paper7.MainSparse
open scoped BigOperators

def safetyExponent (k:ℕ) := 8*(rareConstant k+1)*(k+2)+16
def sizeExponent (k t:ℕ) := t+Nat.clog 2 (t+1)+safetyExponent k
def parameter (k t:ℕ) := 2^sizeExponent k t

private theorem sq_le_twoPow (s:ℕ) (n:4≤s) : s*s≤2^s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases eq:s=4
    · subst s; decide
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
      have prev := ih u (Nat.lt_succ_self _) (by omega)
      have u4 : 4≤u := by omega
      have rest : u+1+u≤u*u := by nlinarith [Nat.mul_le_mul_right u u4]
      rw [pow_succ]
      nlinarith

private theorem clog_guard (k e:ℕ) :
    Nat.clog 2 (4*depthConstant k (2^e)*2^e)≤4+k+(2+e)*k+e := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  let M := 2^e
  have each (i:ℕ) (hi:i∈Finset.range (k-1)) : (3*M)^i≤(4*M)^k := by
    apply (Nat.pow_le_pow_left (by omega : 3*M≤4*M) i).trans
    exact Nat.pow_le_pow_right (by dsimp [M]; positivity) (by have h := Finset.mem_range.mp hi; omega)
  have hsum := Finset.sum_le_sum (s := Finset.range (k-1)) (fun i hi => each i hi)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have size : k-1≤2^k := (Nat.sub_le k 1).trans k.lt_two_pow_self.le
  calc
    _ ≤ 4*(4*((k-1)*(4*M)^k))*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 4 hsum))
    _ ≤ 4*(4*(2^k*(4*M)^k))*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ size)))
    _ = 2^(4+k+(2+e)*k+e) := by dsimp [M]; simp only [pow_add,pow_mul]; ring

private theorem clog_upper (t:ℕ) : 2^Nat.clog 2 (t+1)≤2*(t+1) := by
  cases h:Nat.clog 2 (t+1) with
  | zero => simp; omega
  | succ b =>
    have t0 : 1<t+1 := by
      by_contra! nope
      have : t=0 := by omega
      simp [this] at h
    have sub := Nat.pow_pred_clog_lt_self (by decide : 1<2) t0
    rw [h] at sub
    simp only [Nat.pred_succ] at sub
    rw [pow_succ]
    omega

theorem parameter_scale (k t:ℕ) : parameter k t≤2^(safetyExponent k+1)*2^t*(t+1) := by
  unfold parameter sizeExponent
  rw [pow_add,pow_add,pow_succ]
  have le := Nat.mul_le_mul_right (2^safetyExponent k) (Nat.mul_le_mul_left (2^t) (clog_upper t))
  apply le.trans_eq
  ring

theorem parameter_test (k t:ℕ) :
    2≤parameter k t ∧ rareConstant k≤parameter k t ∧
      rareConstant k*Nat.clog 2 (4*depthConstant k (parameter k t)*parameter k t)*2^t≤parameter k t := by
  let G := rareConstant k
  let L := safetyExponent k
  let E := sizeExponent k t
  have L16 : 16≤L := by dsimp [L,safetyExponent]; omega
  have lb : G*(k+2)*2≤L := by dsimp [L,G,safetyExponent]; nlinarith
  have powL := sq_le_twoPow L (by omega)
  have grows : G*(k+2)*(L+5)≤2^L := by
    apply le_trans _ powL
    have v : L+5≤2*L := by omega
    have step := Nat.mul_le_mul_left (G*(k+2)) v
    nlinarith [Nat.mul_le_mul_right L lb]
  have cs : Nat.clog 2 (t+1)≤t := (Nat.clog_le_iff_le_pow (by decide)).mpr t.lt_two_pow_self
  have en : E≤2*t+L := by dsimp [E,sizeExponent,L]; omega
  have eL : L≤E := by dsimp [E,sizeExponent,L]; omega
  have low : G≤L := by dsimp [G,L,safetyExponent]; nlinarith
  have eP : L≤2^E := eL.trans E.lt_two_pow_self.le
  refine ⟨show 2≤2^E by omega,show G≤2^E from low.trans eP,?_⟩
  have localBound : 4+k+(2+E)*k+E≤(k+2)*(L+5)*(t+1) := by
    have sub := Nat.mul_le_mul_right (k+1) en
    nlinarith [Nat.zero_le (k*t),Nat.mul_le_mul_right (k*t) L16,Nat.mul_le_mul_right t L16]
  have h := (clog_guard k E).trans localBound
  have lift := Nat.mul_le_mul_left G h
  have upper : G*Nat.clog 2 (4*depthConstant k (2^E)*2^E)≤2^L*2^Nat.clog 2 (t+1) := by
    apply lift.trans
    calc
      _ = (G*(k+2)*(L+5))*(t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul grows (Nat.le_pow_clog (by decide) _)
  apply (Nat.mul_le_mul_right (2^t) upper).trans_eq
  unfold parameter sizeExponent
  change _=2^(t+Nat.clog 2 (t+1)+L)
  rw [pow_add,pow_add]
  ring

theorem dyadic_tree {V:Type} [Fintype V] [DecidableEq V] (F:Form V) (k t:ℕ)
    (k2:2≤k) (width:widthAtMost F k) :
    (sparsify F k (parameter k t)).nodes≤
      4*(depthConstant k (parameter k t)*Fintype.card V+1)*2^(Fintype.card V/2^t) := by
  obtain ⟨m,g,h⟩ := parameter_test k t
  simpa using sparsify_exponent F k (parameter k t) 1 (2^t) k2 m (pow_pos (by decide) _) g width (by simpa using h)

end ETHSharpOuter.ThinSparse

#print axioms ETHSharpOuter.ThinSparse.parameter_test
#print axioms ETHSharpOuter.ThinSparse.dyadic_tree
