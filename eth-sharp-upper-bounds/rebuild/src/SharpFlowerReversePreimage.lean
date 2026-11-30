import SharpFlowerReversePolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace ReverseBitmap
variable {k : ℕ}

theorem size_budget (x : ReverseBitmap k) :
    x.budget≤4*(x.compact.length+1)*(x.compact.length+2) := by
  have z : x.compact.length=2*x.slots+x.bitmap.length+1 := by
    simp only [compact,pair_length,tally,List.length_replicate]
  have a : x.bitmap.length+1≤x.compact.length+1 := by omega
  have b : x.slots+2≤x.compact.length+2 := by omega
  unfold budget
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b

theorem raw_size (x : ReverseBitmap k) :
    x.rawRows.src.length≤x.budget := by
  have p := x.state_bound x.bitmap.length le_rfl
  simp only [state,pair_length] at p
  change (records (x.acc x.bitmap.length)).length≤_
  omega

private theorem init_ (k : ℕ) :
    Prints (compact (k:=k)) (fun x=>x.state 0) := by
  let s := compact (k:=k)
  have n : Prints s (fun x=>tally x.slots) := fst_ _ _
  have bytes : Prints s (fun x=>x.bitmap) := snd_ _ _
  exact ((constant s (tally 0)).both n).both (bytes.both (constant s []))

private theorem final_ (k : ℕ) :
    Prints (fun x : ReverseBitmap k=>pair (x.state x.bitmap.length) x.compact)
      (fun x=>x.rawRows.src) := by
  have s : Prints (fun x : ReverseBitmap k=>pair (x.state x.bitmap.length) x.compact)
      (fun x=>x.state x.bitmap.length) := fst_ _ _
  exact s.second.second

/-- Serialize the raw preimage of the actual source bitmap, including all
true aliases; its order is the physically read ordinal order. This stage
does not claim the raw list is deduplicated. -/
theorem actual_preimage (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e C c : ℕ, ∀ x : ReverseBitmap k,
      let S:=x.compact.length+1
      let B:=4*S*(S+1)
      let fixed:=K*(2*B+1)^e
      let price:=72*(B+1)+28*(A*(B+2)^a)+64
      let printCost:=C*(S+B)^c
      ∃ t≤printCost+fixed+S*price, ∃ R≤printCost+fixed+price,
        FileCall.Returns Z o (Fields.word x.compact) (Fields.word x.rawRows.src) t R := by
  obtain ⟨D,d,A,a,K,e,walk⟩ := actual_reverse_raw_poly k
  obtain ⟨Z,o,C,c,go⟩ := callback (init_ k) (final_ k) D d
  refine ⟨Z,o,A,a,K,e,C,c,?_⟩
  intro x
  let S:=x.compact.length+1
  let B:=4*S*(S+1)
  let b:=x.budget
  let fixed:=K*(2*B+1)^e
  let price:=72*(B+1)+28*(A*(B+2)^a)+64
  let printCost:=C*(S+B)^c
  let stepPrice:=72*(b+1)+28*(A*(b+2)^a)+64
  let addCost:=C*(x.compact.length+(x.state x.bitmap.length).length+1)^c
  have len : x.bitmap.length≤S := by
    unfold S
    simp only [compact,pair_length]
    omega
  have cap : b≤B := x.size_budget
  have fixedB : K*(2*b+1)^e≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have priceB : stepPrice≤price := by
    have z := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right cap 2) a)
    unfold stepPrice price
    omega
  have printB : addCost≤printCost := by
    have h := x.state_bound x.bitmap.length le_rfl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have e : x.compact.length+1=S := rfl;omega) _)
  have allPrice : x.bitmap.length*stepPrice≤S*price := Nat.mul_le_mul len priceB
  obtain ⟨u,hu,W,hW,ret⟩ := walk x
  obtain ⟨v,hv,out⟩ := go x u W ret
  change v≤addCost+u at hv
  change u≤K*(2*b+1)^e+x.bitmap.length*stepPrice at hu
  change W≤K*(2*b+1)^e+stepPrice at hW
  refine ⟨v,?_,addCost+W,?_,out⟩
  · change v≤printCost+fixed+S*price
    omega
  · change addCost+W≤printCost+fixed+price
    omega

#print axioms actual_preimage
#print axioms raw_size
end ReverseBitmap
end ETHSharpOuter.SparseDfs.Flower
