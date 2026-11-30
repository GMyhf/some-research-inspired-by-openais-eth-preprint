import Paper7.AlgebraPermissionBlockFeatures

/-! The parity powers and all digits of a fixed short residue class use
explicit arithmetic gates. Their integer executions select exactly the
matching class modulo the requested output precision. -/

namespace Paper7.PermissionResidueCircuit

open TreeDescent NativeComplexity FinitePrecision PermissionChartCircuit
open scoped BigOperators Classical

def squaring : ℕ → Code Unit
  | 0 => read ()
  | w+1 => .seq (squaring w) (.gate .mul (.inl ()) (.inl ()))

theorem squaring_cost (w : ℕ) : (squaring w).gates = w := by
  induction w with
  | zero => rfl
  | succ w ih => change (squaring w).gates + 1 = _; rw [ih]

theorem squaring_run (w : ℕ) (z : ℤ) : (squaring w).run (fun _ => z) () = z^(2^w) := by
  induction w with
  | zero => simp [squaring]
  | succ w ih =>
    change (squaring w).run (fun _=>z) () * (squaring w).run (fun _=>z) () = _
    rw [ih,pow_succ (2:ℕ),pow_mul,sq]

def hit {I : Type} (w : ℕ) (j : I) (c : ℤ) : Code I :=
  let difference := join .add (read j) (lit (-c))
  join .add (lit 1) (join .mul (lit (-1)) (.seq difference (squaring w)))

theorem hit_cost {I : Type} (w : ℕ) (j : I) (c : ℤ) : (hit w j c).gates = w+3 := by
  simp only [hit,join_cost,read_cost,lit_cost,Circuit.gates,squaring_cost]; omega

theorem hit_run {I : Type} (w : ℕ) (x : I→ℤ) (j : I) (c : ℤ) :
    (hit w j c).run x () ≡ (if x j ≡ c [ZMOD 2] then 1 else 0) [ZMOD (2:ℤ)^w] := by
  change 1 + (-1) * (squaring w).run (fun _=>x j + -c) () ≡ _ [ZMOD _]
  rw [squaring_run]
  have h := (parity_power (x j - c) w).sub_left 1
  have iff : x j-c ≡ 0 [ZMOD 2] ↔ x j ≡ c [ZMOD 2] := by
    rw [Int.modEq_zero_iff_dvd,Int.modEq_iff_dvd]; exact dvd_sub_comm
  simp only [iff] at h
  by_cases e : x j ≡ c [ZMOD 2] <;> simpa [e,sub_eq_add_neg] using h

def flag (r : ℤ) (w : ℕ) : (s : ℕ) → Code (Fin (s+1))
  | 0 => lit 1
  | s+1 =>
    let old := Circuit.seq (.wiring (fun i : Fin (s+1) => .inl i.castSucc)) (flag r w s)
    join .mul old (hit w ⟨s,by omega⟩ (deltaIter r s))

theorem flag_cost (r : ℤ) (w s : ℕ) : (flag r w s).gates = s*(w+4) := by
  induction s with
  | zero => simp [flag]
  | succ s ih =>
    simp only [flag,join_cost,Circuit.gates,ih,hit_cost]
    ring

def state (s : ℕ) (x : ℤ) (i : Fin (s+1)) := deltaIter x i.val

theorem flag_run (r : ℤ) (w s : ℕ) (x : ℤ) :
    (flag r w s).run (state s x) () ≡ (if x ≡ r [ZMOD (2:ℤ)^s] then 1 else 0) [ZMOD (2:ℤ)^w] := by
  induction s with
  | zero => simp [flag,Int.ModEq]
  | succ s ih =>
    have h := ih.mul (hit_run w (state (s+1) x) ⟨s,by omega⟩ (deltaIter r s))
    change (flag r w s).run (state s x) () *
      (hit w ⟨s,by omega⟩ (deltaIter r s)).run (state (s+1) x) () ≡ _ [ZMOD _]
    simp only [fermat_next_digit_iff]
    change _ ≡ (if x ≡ r [ZMOD (2:ℤ)^s] then 1 else 0) *
      (if deltaIter x s ≡ deltaIter r s [ZMOD 2] then 1 else 0) [ZMOD _] at h
    split_ifs at h ⊢ <;> simp_all

def sumCode {I : Type} : (m : ℕ) → (Fin m → Code I) → Code I
  | 0, _ => lit 0
  | m+1,c => join .add (c 0) (sumCode m (fun i => c i.succ))

theorem sumCode_run {I : Type} (m : ℕ) (c : Fin m → Code I) (x : I → ℤ) :
    (sumCode m c).run x () = ∑ i, (c i).run x () := by
  induction m with
  | zero => simp [sumCode]
  | succ m ih => rw [sumCode,join_run,Fin.sum_univ_succ,show Op.eval .add = (·+· : ℤ→ℤ→ℤ) from rfl,ih]

theorem sumCode_cost {I : Type} (m : ℕ) (c : Fin m → Code I) :
    (sumCode m c).gates = m + ∑ i, (c i).gates := by
  induction m with
  | zero => simp [sumCode]
  | succ m ih => rw [sumCode,join_cost,Fin.sum_univ_succ,ih]; omega

def selector (s w : ℕ) (r : Fin (2^s)) (bit : Option (Fin s)) : Code (Fin (s+1)) :=
  let value : Code (Fin (s+1)) := match bit with
    | none => .seq (read (Fin.last s)) (inverse (r.val : ℤ) s w)
    | some i => lit ((r.val.testBit i.val).toNat : ℤ)
  join .mul (flag r.val w s) value

def post (s w : ℕ) (bit : Option (Fin s)) : Code (Fin (s+1)) := sumCode (2^s) (fun r => selector s w r bit)

def target (s : ℕ) (x : ℕ) : Option (Fin s) → ℤ
  | none => ((x / 2^s : ℕ) : ℤ)
  | some i => (x.testBit i.val).toNat

theorem post_cost (s w : ℕ) (bit : Option (Fin s)) :
    (post s w bit).gates ≤ 2^s*(s*(w+4)+w*(6*s+3)+2) := by
  have each (r : Fin (2^s)) : (selector s w r bit).gates ≤ s*(w+4)+w*(6*s+3)+1 := by
    cases bit <;> simp only [selector,join_cost,flag_cost,Circuit.gates,read_cost,lit_cost,inverse_cost] <;> omega
  have fee := Finset.sum_le_sum (s := Finset.univ) (fun r _ => each r)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at fee
  rw [post,sumCode_cost]
  exact (Nat.add_le_add_left fee _).trans_eq (by simp only [Nat.cast_id]; ring)

private theorem sum_mod {I : Type} (a : Finset I) (v z : I → ℤ) (m : ℤ)
    (ok : ∀ i ∈ a, v i ≡ z i [ZMOD m]) : ∑ i ∈ a, v i ≡ ∑ i ∈ a, z i [ZMOD m] := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih => simp only [Finset.sum_insert hi]; exact (ok i (by simp)).add (ih (fun j hj => ok j (by simp [hj])))

theorem post_run (s w : ℕ) (x : ℕ) (bit : Option (Fin s)) :
    (post s w bit).run (state s x) () ≡ target s x bit [ZMOD (2:ℤ)^w] := by
  let i : Fin (2^s) := ⟨x % 2^s, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have same (r : Fin (2^s)) : (x:ℤ) ≡ (r.val:ℤ) [ZMOD (2:ℤ)^s] ↔ i = r := by
    rw [←Nat.cast_ofNat (R := ℤ) (n := 2),←Nat.cast_pow,Int.natCast_modEq_iff,Fin.ext_iff]
    change x%2^s = r.val%2^s ↔ _
    rw [Nat.mod_eq_of_lt r.isLt]
  have decomp : (i.val:ℤ)+(2:ℤ)^s*((x/2^s:ℕ):ℤ)=x := by
    exact_mod_cast Nat.mod_add_div x (2^s)
  have chart := inverse_fermat_chart (i.val:ℤ) ((x/2^s:ℕ):ℤ) s w
  rw [decomp] at chart
  have piece (r : Fin (2^s)) : (selector s w r bit).run (state s x) () ≡
      (if i = r then target s x bit else 0) [ZMOD (2:ℤ)^w] := by
    have f := flag_run (r.val:ℤ) w s x
    simp only [same] at f
    by_cases e : i=r
    · subst r
      rw [if_pos rfl] at f ⊢
      cases bit with
      | none =>
        change _ * (inverse (i.val:ℤ) s w).run (fun _=>deltaIter x s) () ≡ _ [ZMOD _]
        rw [inverse_run]
        simpa only [one_mul,target] using f.mul chart
      | some j =>
        have d : i.val.testBit j.val = x.testBit j.val := by simp [i,Nat.testBit_mod_two_pow,j.isLt]
        change _ * ((i.val.testBit j.val).toNat:ℤ) ≡ _ [ZMOD _]
        simpa only [one_mul,target,d] using f.mul_right ((i.val.testBit j.val).toNat : ℤ)
    · rw [if_neg e] at f ⊢
      unfold selector
      rw [join_run]
      exact (f.mul_right _).trans (by simp)
  rw [post,sumCode_run]
  have all := sum_mod Finset.univ _ _ ((2:ℤ)^w) (fun r _ => piece r)
  simpa only [Finset.sum_ite_eq, Finset.mem_univ,if_true] using all

#print axioms flag_cost
#print axioms flag_run
#print axioms post_cost
#print axioms post_run

end Paper7.PermissionResidueCircuit
