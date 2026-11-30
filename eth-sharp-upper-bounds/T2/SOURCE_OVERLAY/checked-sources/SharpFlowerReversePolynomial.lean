import SharpFlowerShapeBounds
import SharpFlowerLocalPolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace ReverseBitmap
variable {k : ℕ}
def budget (x : ReverseBitmap k) : ℕ :=
  4*(x.bitmap.length+1)*(x.slots+2)

theorem state_bound (x : ReverseBitmap k) (j : ℕ) (h:j≤x.bitmap.length) :
    (x.state j).length≤x.budget := by
  have q : (records (x.acc j)).length≤x.bitmap.length*(2*x.slots+1) := by
    rw [records_len]
    exact Nat.mul_le_mul_right _ ((x.acc_len_le j).trans h)
  have g : (x.bitmap.drop j).length≤x.bitmap.length := by
    rw [List.length_drop]
    exact Nat.sub_le _ _
  simp only [state,budget,pair_length,tally,List.length_replicate]
  have p : (x.bitmap.length+1)*(x.slots+2)=
      x.bitmap.length*x.slots+2*x.bitmap.length+x.slots+2 := by ring
  have pp : x.bitmap.length*(2*x.slots+1)=
      2*(x.bitmap.length*x.slots)+x.bitmap.length := by ring
  rw [Nat.mul_assoc 4,p]
  rw [pp] at q
  omega

end ReverseBitmap

/-- Explicit clock and head radius of the genuine rank-bitmap reverse
traversal, covering false and alias lanes and its retained row spool. -/
theorem actual_reverse_raw_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ x : ReverseBitmap k,
      let B:=x.budget
      let N:=x.bitmap.length
      let fixed:=K*(2*B+1)^e
      let price:=72*(B+1)+28*(A*(B+2)^a)+64
      ∃ t≤fixed+N*price, ∃ R≤fixed+price,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state N)) t R := by
  obtain ⟨Z,o,A,a,K,e,work⟩ := actual_reverse_raw k
  refine ⟨Z,o,A,a,K,e,?_⟩
  intro x
  let B:=x.budget
  let N:=x.bitmap.length
  let fixed:=K*(2*B+1)^e
  let price:=72*(B+1)+28*(A*(B+2)^a)+64
  let T:=fun j=>A*((false::x.state j).length+1)^a
  let F:=K*((x.state 0).length+(x.state N).length+1)^e
  have tariff (j : ℕ) (h:j<N) : T j≤A*(B+2)^a := by
    have z := x.state_bound j h.le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_cons];omega) _)
  have xx := controller_tariff x.state T T N B (A*(B+2)^a) (x.state_bound) tariff tariff
  have z0 := x.state_bound 0 (Nat.zero_le _)
  have zn := x.state_bound N le_rfl
  have fx : F≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨t,ht,ret⟩ := work x
  change t≤F+spent x.state T N at ht
  have a := xx.1
  have b := xx.2
  change spent x.state T N≤N*price at a
  change spaceAt x.state T N≤price at b
  refine ⟨t,?_,max F (spaceAt x.state T N),?_,ret⟩
  · change t≤fixed+N*price
    exact ht.trans (Nat.add_le_add fx a)
  · change max F (spaceAt x.state T N)≤fixed+price
    exact max_le (fx.trans (Nat.le_add_right _ _)) (b.trans (Nat.le_add_left _ _))

#print axioms ReverseBitmap.state_bound
#print axioms actual_reverse_raw_poly
end ETHSharpOuter.SparseDfs.Flower
