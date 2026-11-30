import Paper7.NormalBarrierQuotientShifts

/-! A bounded tail-recursive index loop. The loop constructs the
current word on demand and stops as soon as its Boolean test succeeds.
It records actual tests and the sum of their reported inner operations. -/

namespace Paper7.NormalBarrier.BinaryModulus

structure Scan (m : ℕ) where
  hit : Option (Fin m)
  calls : ℕ
  work : ℕ

def scanAux (test : Fin m → Bool × ℕ) : (l : ℕ) → l≤m → ℕ → ℕ → Scan m
  | 0,_,c,s => ⟨none,c,s⟩
  | l+1,ok,c,s =>
    let i : Fin m := ⟨l,ok⟩
    let v := test i
    if v.1 then ⟨some i,c+1,s+v.2⟩
    else scanAux test l (Nat.le_of_succ_le ok) (c+1) (s+v.2)

def scan (test : Fin m → Bool × ℕ) := scanAux test m le_rfl 0 0

theorem scanAux_spec (test : Fin m → Bool × ℕ) (l : ℕ) (ok : l≤m) (c s : ℕ) :
    match (scanAux test l ok c s).hit with
    | some i => i.val<l ∧ (test i).1=true
    | none => ∀i : Fin m,i.val<l → (test i).1=false := by
  induction l generalizing c s with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ l ih =>
    let i : Fin m := ⟨l,ok⟩
    by_cases yes : (test i).1=true
    · simp only [scanAux,show (test ⟨l,ok⟩).1=true from yes,if_true]
      exact ⟨Nat.lt_succ_self l,trivial⟩
    · have no : (test i).1=false := Bool.eq_false_iff.mpr yes
      simp only [scanAux,show (test ⟨l,ok⟩).1=false from no,Bool.false_eq_true,if_false]
      have child := ih (Nat.le_of_succ_le ok) (c+1) (s+(test i).2)
      cases eq : (scanAux test l (Nat.le_of_succ_le ok) (c+1) (s+(test i).2)).hit with
      | none =>
        rw [eq] at child
        intro j bound
        by_cases below : j.val<l
        · exact child j below
        · have same : j=i := Fin.ext (show j.val=l by omega)
          exact same ▸ no
      | some j =>
        rw [eq] at child
        exact ⟨child.1.trans (Nat.lt_succ_self _),child.2⟩

theorem scan_none (test : Fin m → Bool × ℕ) :
    (scan test).hit=none ↔ ∀i,(test i).1=false := by
  have h := scanAux_spec test m le_rfl 0 0
  change (match (scan test).hit with | some i => _ | none => _) at h
  cases eq : (scan test).hit with
  | none =>
    rw [eq] at h
    exact ⟨fun _ i => h i i.isLt,fun _ => rfl⟩
  | some i =>
    rw [eq] at h
    exact ⟨by simp,fun deny => by have := deny i; rw [h.2] at this; contradiction⟩

theorem scan_some (test : Fin m → Bool × ℕ) {i : Fin m} (hit : (scan test).hit=some i) :
    (test i).1=true := by
  have h := scanAux_spec test m le_rfl 0 0
  change (match (scan test).hit with | some i => _ | none => _) at h
  rw [hit] at h
  exact h.2

theorem scanAux_cost (test : Fin m → Bool × ℕ) (cap : ℕ) (small : ∀i,(test i).2≤cap)
    (l : ℕ) (ok : l≤m) (c s : ℕ) :
    (scanAux test l ok c s).calls≤c+l ∧ (scanAux test l ok c s).work≤s+l*cap := by
  induction l generalizing c s with
  | zero => exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | succ l ih =>
    let i : Fin m := ⟨l,ok⟩
    have cost := small i
    have child := ih (Nat.le_of_succ_le ok) (c+1) (s+(test i).2)
    dsimp only [scanAux]
    split
    · constructor
      · dsimp only; omega
      · dsimp only; rw [Nat.succ_mul]; have := small ⟨l,ok⟩; omega
    · constructor
      · exact child.1.trans_eq (by omega)
      · apply child.2.trans
        rw [Nat.succ_mul]
        omega

theorem scan_cost (test : Fin m → Bool × ℕ) (cap : ℕ) (small : ∀i,(test i).2≤cap) :
    (scan test).calls≤m ∧ (scan test).work≤m*cap := by
  simpa only [scan,Nat.zero_add] using scanAux_cost test cap small m le_rfl 0 0

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.scan_cost
