import Paper7.CircuitOracleSquareMachine

/-! Every physical step of the same fixed program is absorbed by a
constant times the integral square root in the exponent. The estimate
is uniform in the original input and in all raw oracle answers. -/
namespace Paper7.CircuitLanguages.Relativized.SquareMachine
open Counter

set_option maxHeartbeats 1300000 in
theorem budget (m : Program) (d : Option ℕ) :
    ∃K,∀n,cost m d n≤2^(K*(Fields.root 1 n+1)) := by
  let c := (lead m d).length
  let k := m.2.2.2
  refine ⟨(c+k+20)*(2*k+7),?_⟩
  intro n
  let s := Fields.root 1 n
  let H := s+c+k+20
  let B := 2^H
  let b := n+2
  let v := n+c
  let e := Fields.root 1 v
  have nBound : n≤s^2 := (Fields.minima 1 n).1
  have HB : H≤B := (Nat.lt_two_pow_self (n:=H)).le
  have large : 20≤B := by dsimp only [H] at HB;omega
  have kB : k+1≤B := by dsimp only [H] at HB;omega
  have cB : c+5≤B := by dsimp only [H] at HB;omega
  have nH : n+2≤H^2 := by
    have low : s+2≤H := by dsimp only [H];omega
    apply Nat.le_trans _ (Nat.pow_le_pow_left low 2)
    nlinarith only [nBound,Nat.zero_le s]
  have vH : v≤H^2 := by
    have low : s+c+1≤H := by dsimp only [H];omega
    apply Nat.le_trans _ (Nat.pow_le_pow_left low 2)
    dsimp only [v]
    nlinarith only [nBound,Nat.zero_le (s*c),Nat.zero_le (c^2),Nat.zero_le s,Nat.zero_le c]
  have bB : b≤B^2 := nH.trans (Nat.pow_le_pow_left HB 2)
  have vB := vH.trans (Nat.pow_le_pow_left HB 2)
  have eH : e≤H := (Fields.minima 1 v).2 H vH
  have expB : 2^e≤B := Nat.pow_le_pow_right (by decide) eH
  have eB := eH.trans HB
  have q3 : 14*B^2+8≤B^3 := by
    have h := Nat.mul_le_mul_right (B^2) large
    nlinarith
  have factor : 10*b+6≤B^3 := by omega
  have basePow : b^k≤B^(2*k) := by rw [pow_mul];exact Nat.pow_le_pow_left bB _
  have product : (k+1)*(10*b+6)*b^k≤B^(2*k+4) := by
    calc
      _ ≤ B*B^3*B^(2*k) := Nat.mul_le_mul (Nat.mul_le_mul kB factor) basePow
      _ = _ := by rw [pow_add];ring
  have hw : PowerCounter.clock b k≤B^(2*k+4) :=
    (PowerCounter.clock_bound b k (by dsimp [b];omega)).trans product
  let R := B^(2*k+6)
  have pR (j : ℕ) (hj : j≤2*k+6) : B^j≤R := Nat.pow_le_pow_right (by omega) hj
  have A : B≤R := (show B=B^1 by simp) ▸ pR 1 (by omega)
  have sqR := pR 2 (by omega)
  have cuR := pR 3 (by omega)
  have qR := pR (2*k) (by omega)
  have wR := pR (2*k+4) (by omega)
  have growthOne : (14*v+8)*v≤B^5 := by
    calc
      _ ≤ B^3*B^2 := Nat.mul_le_mul (by omega) vB
      _ = B^5 := by ring
  have growthTwo : (10*2^e+5)*e≤B^3 := by
    have middle : 10*2^e+5≤B^2 := by
      have h := Nat.mul_le_mul_right B large
      nlinarith
    calc
      _ ≤ B^2*B := Nat.mul_le_mul middle eB
      _ = B^3 := by ring
  have gR := pR 5 (by omega)
  have bBig : 3*b^k+1≤B^(2*k+4) := by
    rw [pow_add]
    have h : 4≤B^4 := by nlinarith [Nat.one_le_pow 4 B (by omega)]
    have more := Nat.mul_le_mul_left (B^(2*k)) h
    have pos := Nat.one_le_pow (2*k) B (by omega)
    omega
  have headerTime : 3*n+2*c+8+1≤B^3 := by
    have BB : B≤B^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (n:=B) (by omega) (show 1≤2 by decide)
    dsimp only [b] at bB
    omega
  have growthCost : Padding.growthCost v≤5*R := by
    change (14*v+8)*v+1+1+((10*2^e+5)*e+2+3*2^e)≤5*R
    have h : 3*B+4≤B^2 := by nlinarith only [large,Nat.mul_le_mul_right B large]
    omega
  have whole : cost m d n≤10*R := by
    change 3*n+2*c+8+1+(c+5+(PowerCounter.clock b k+(3*b^k+1))+Padding.growthCost v)+3≤10*R
    omega
  calc
    cost m d n ≤ 10*R := whole
    _ ≤ B^(2*k+7) := by
      rw [show 2*k+7=(2*k+6)+1 by omega,pow_succ]
      rw [Nat.mul_comm 10 R]
      exact Nat.mul_le_mul_left R (by omega)
    _ = 2^(H*(2*k+7)) := (pow_mul ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h : H≤(c+k+20)*(s+1) := by
        have positive : 1≤c+k+20 := by omega
        have grows := Nat.mul_le_mul_left s positive
        dsimp only [H]
        nlinarith only [grows]
      calc
        H*(2*k+7) ≤ ((c+k+20)*(s+1))*(2*k+7) := Nat.mul_le_mul_right _ h
        _ = _ := by ring

theorem uniform (m : Program) (rawBits : Raw→Bool) :
    let A := (Payload.scheme growth).oracle rawBits
    ∃K,DecidesWithin (writer m none).ask A (fun x =>
      0<m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1))
      (fun n => 2^(K*(Fields.root 1 n+1))) := by
  obtain ⟨K,clock⟩ := budget m none
  refine ⟨K,fun x => ?_⟩
  obtain ⟨t,le,halt,answer⟩ := decision m rawBits x
  exact ⟨t,le.trans (clock x.1),halt,answer⟩

end Paper7.CircuitLanguages.Relativized.SquareMachine
#print axioms Paper7.CircuitLanguages.Relativized.SquareMachine.uniform
