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

namespace RawScan

private theorem append_at_most_one {α β : Type} (g : α→List β) (h : ∀ a,(g a).length≤1)
    (xs : List α) : (xs.flatMap g).length≤xs.length := by
  induction xs with
  | nil => rfl
  | cons a more ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have p := h a
    omega

theorem prefix_len (x : RawScan) (b : Bool) (j : ℕ) :
    (x.acc b j).length≤x.rows.length+(if b then x.units.length else 1) := by
  let g : Finset (Fin x.n)→List (Finset (Fin x.n)) := fun C=>RawChildRow (x.row C) b
  have a := append_at_most_one g (fun C=>by
    unfold g
    by_cases q:(x.row C).hit <;> cases b <;> simp [RawChildRow,q]) (x.rows.take j).reverse
  have h := List.length_take_le' j x.rows
  rw [List.length_reverse] at a
  change (((x.rows.take j).reverse.flatMap g) ++ (if b then x.units else [x.H])).length≤_
  rw [List.length_append]
  cases b
  · exact Nat.add_le_add_right (a.trans h) 1
  · exact Nat.add_le_add_right (a.trans h) x.units.length

def bound (x : RawScan) : ℕ :=
  16*(x.n+x.target+1+(records x.rows).length+(records x.units).length)

theorem state_bound (x : RawScan) (j : ℕ) :
    (x.state j).length≤x.bound := by
  have l : (records (x.acc false j)).length≤(records x.rows).length+2*x.n+1 := by
    have p : (x.acc false j).length≤x.rows.length+1 := x.prefix_len false j
    rw [records_len,records_len]
    have q := Nat.mul_le_mul_right (2*x.n+1) p
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using q
  have r : (records (x.acc true j)).length≤(records x.rows).length+(records x.units).length := by
    have p : (x.acc true j).length≤x.rows.length+x.units.length := x.prefix_len true j
    have q := Nat.mul_le_mul_right (2*x.n+1) p
    rw [records_len,records_len,records_len]
    simpa only [Nat.add_mul] using q
  have d : (records (x.rows.drop j)).length≤(records x.rows).length := by
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold state rawState bound
  simp only [pair_length,bits,List.length_ofFn,tally,List.length_replicate]
  omega
end RawScan

/-- Full real two-sided raw child collection with polynomial prefix and
whole-run bounds. This does not claim a free normalized packet. -/
theorem actual_raw_collector_poly :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ x : RawScan,
      let B:=x.bound
      let N:=x.rows.length
      let fixed:=K*(2*B+1)^e
      let price:=72*(B+1)+28*(A*(B+2)^a)+64
      ∃ t≤fixed+N*price, ∃ R≤fixed+price,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state N)) t R := by
  obtain ⟨D,d,A,a,K,e,go⟩ := actual_raw_collector
  refine ⟨D,d,A,a,K,e,?_⟩
  intro x
  let B:=x.bound
  let N:=x.rows.length
  let fixed:=K*(2*B+1)^e
  let price:=72*(B+1)+28*(A*(B+2)^a)+64
  let T:=fun j=>A*((false::x.state j).length+1)^a
  let F:=K*((x.state 0).length+(x.state N).length+1)^e
  have tariff (j : ℕ) (_:j<N) : T j≤A*(B+2)^a := by
    have b := x.state_bound j
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_cons];omega) _)
  have both := controller_tariff x.state T T N B (A*(B+2)^a) (fun j _=>x.state_bound j) tariff tariff
  have p := x.state_bound 0
  have q := x.state_bound N
  have f : F≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨t,ht,ret⟩ := go x
  change t≤F+spent x.state T N at ht
  have time : spent x.state T N≤N*price := both.1
  have room : spaceAt x.state T N≤price := both.2
  refine ⟨t,?_,max F (spaceAt x.state T N),?_,ret⟩
  · change t≤fixed+N*price
    exact ht.trans (Nat.add_le_add f time)
  · change max F (spaceAt x.state T N)≤fixed+price
    exact max_le (f.trans (Nat.le_add_right _ _)) (room.trans (Nat.le_add_left _ _))

#print axioms actual_raw_collector_poly
end ETHSharpOuter.SparseDfs.Flower
