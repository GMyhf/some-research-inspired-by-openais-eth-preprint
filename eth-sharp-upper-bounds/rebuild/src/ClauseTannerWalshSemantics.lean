import BinaryWalshStream

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh ETHSharpOuter.Greedy
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence
open scoped BigOperators

def dotCount {r : Nat} (u v : Fin r→Bool) : Nat :=
  ∑ j,(v j && u j).toNat

theorem parity_dot {r : Nat} (u v : Fin r→Bool) :
    passes u v ↔ Even (dotCount u v) := by
  unfold passes rowPass dotCount
  rw [count_as_sum]
  have h (b : Bool) : (if b=true then (1:Nat) else 0)=b.toNat := by cases b <;> rfl
  simp only [h]

theorem literal_character {r : Nat} (u v : Fin r→Bool) :
    characterInt (fun i=>bitF2 (u i)) (fun i=>bitF2 (v i)) =
      if passes u v then 1 else -1 := by
  have signs (a b : Bool) :
      (if bitF2 a*bitF2 b=0 then (1:Int) else -1)=(-1:Int)^(b&&a).toNat := by
    cases a <;> cases b <;> simp [bitF2]
  unfold characterInt
  simp_rw [signs]
  rw [Finset.prod_pow_eq_pow_sum,neg_one_pow_eq_ite]
  have eq : passes u v ↔ Even (∑ j,(v j && u j).toNat) := parity_dot u v
  by_cases h : passes u v
  · simp [h, eq.mp h]
  · have nh : ¬ Even (∑ j,(v j && u j).toNat) := fun x => h (eq.mpr x)
    simp [h, nh]

def oddCount {r D : Nat} (u : Fin r→Bool) (v : Fin D→Fin r→Bool) : Nat :=
  ∑ i,(decide (¬passes u (v i))).toNat

theorem literal_walsh_sum {r D : Nat} (u : Fin r→Bool) (v : Fin D→Fin r→Bool) :
    walshInt (fun i j=>bitF2 (v i j)) (fun j=>bitF2 (u j)) =
      (D:Int)-2*(oddCount u v : Int) := by
  have represent (i : Fin D) :
      (if passes u (v i) then (1:Int) else -1)=1-2*((decide (¬passes u (v i))).toNat:Int) := by
    by_cases h : passes u (v i) <;> simp [h]
  unfold walshInt oddCount
  simp_rw [literal_character,represent]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Nat.cast_sum]
  simp

#print axioms parity_dot
#print axioms literal_character
#print axioms literal_walsh_sum
end SharpETH.GeneralSender.ClauseBank

