import BinaryLocalSearch

namespace ETHSharpOuter.BinaryLocal

private def boolFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun n := decide (n.val=1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Exact executable bit rank, not an enumeration list. -/
def wordRank (d : ℕ) : Word d ≃ Fin (2^d) :=
  (Equiv.piCongrRight (fun _ : Fin d => boolFin)).trans finFunctionFinEquiv

def flatten (c d : ℕ) : Matrix c d ≃ Word (c*d) where
  toFun Q j := Q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun w r i := w (finProdFinEquiv (r,i))
  left_inv Q := by ext r i; simp
  right_inv w := by funext j; exact congrArg w (finProdFinEquiv.apply_symm_apply j)

def matrixRank (c d : ℕ) : Matrix c d ≃ Fin (2^(c*d)) := (flatten c d).trans (wordRank _)

def wordAt (d j : ℕ) : Word d := (wordRank d).symm (Fin.ofNat (2^d) j)
def matrixAt (c d j : ℕ) : Matrix c d := (matrixRank c d).symm (Fin.ofNat (2^(c*d)) j)

theorem wordAt_surjective (d : ℕ) (w : Word d) :
    ∃ j < 2^d, wordAt d j = w := by
  let j := wordRank d w
  refine ⟨j.val,j.isLt,?_⟩
  unfold wordAt
  have h : Fin.ofNat (2^d) j.val = j := by
    apply Fin.ext
    change j.val % (2^d) = j.val
    exact Nat.mod_eq_of_lt j.isLt
  rw [h]
  exact (wordRank d).symm_apply_apply w

theorem matrixAt_surjective (c d : ℕ) (Q : Matrix c d) :
    ∃ j < 2^(c*d), matrixAt c d j = Q := by
  let j := matrixRank c d Q
  refine ⟨j.val,j.isLt,?_⟩
  unfold matrixAt
  have h : Fin.ofNat (2^(c*d)) j.val = j := by
    apply Fin.ext
    change j.val % (2^(c*d)) = j.val
    exact Nat.mod_eq_of_lt j.isLt
  rw [h]
  exact (matrixRank c d).symm_apply_apply Q

/-- Sequential rank scanning, with numeric budget and cursor, no input
list of ranks. Finite pure Lean operation count, not a machine trace. -/
def rankedFind (test : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel+1, current =>
      if test current then some current else rankedFind test fuel (current+1)

theorem ranked_none_iff (test : ℕ → Bool) (fuel current : ℕ) :
    rankedFind test fuel current = none ↔
      ∀ j, current ≤ j → j < current+fuel → test j = false := by
  induction fuel generalizing current with
  | zero => simp [rankedFind]; omega
  | succ fuel ih =>
    unfold rankedFind
    cases h : test current
    · simp only [Bool.false_eq_true, if_false, ih]
      constructor
      · intro all j hj h'
        by_cases e : j=current
        · simpa [e] using h
        · exact all j (by omega) (by omega)
      · intro all j hj h'
        exact all j (by omega) (by omega)
    · simp only [if_true, reduceCtorEq, false_iff]
      intro all
      have no := all current le_rfl (by omega)
      simp [h] at no

theorem ranked_hit (test : ℕ → Bool) (fuel current j : ℕ)
    (h : rankedFind test fuel current = some j) :
    current ≤ j ∧ j < current+fuel ∧ test j = true ∧
      (∀ t, current≤t → t<j → test t=false) := by
  induction fuel generalizing current with
  | zero => simp [rankedFind] at h
  | succ fuel ih =>
    unfold rankedFind at h
    cases b : test current
    · simp only [b, Bool.false_eq_true, if_false] at h
      obtain ⟨lo,hi,g,first⟩ := ih (current+1) h
      exact ⟨by omega,by omega,g,fun t ht hlt => by
        by_cases e : t=current
        · simpa [e] using b
        · exact first t (by omega) hlt⟩
    · simp only [b, if_true, Option.some.injEq] at h
      subst j
      exact ⟨le_rfl,by omega,b,by omega⟩

def weight {d : ℕ} (w : Word d) : ℕ := (Finset.univ.filter fun i => w i).card

def forbiddenSmall (d r : ℕ) : Finset (Word d) :=
  Finset.univ.filter (fun w => 0 < weight w ∧ weight w < r)

def badAt (c d r : ℕ) (Q : Matrix c d) (j : ℕ) : Bool :=
  let w := wordAt d j
  decide (0 < weight w ∧ weight w < r ∧ ∀ a : Fin c, passes w (Q a))

def rankedGood (c d r j : ℕ) : Bool :=
  (rankedFind (badAt c d r (matrixAt c d j)) (2^d) 0).isNone

def searchRank (c d r : ℕ) : Option ℕ := rankedFind (rankedGood c d r) (2^(c*d)) 0

theorem ranked_good_spec (c d r j : ℕ) :
    rankedGood c d r j = true ↔ good (forbiddenSmall d r) (matrixAt c d j) := by
  unfold rankedGood
  rw [Option.isNone_iff_eq_none, ranked_none_iff]
  constructor
  · intro no w hw
    have hw' : 0 < weight w ∧ weight w < r := by simpa [forbiddenSmall] using hw
    obtain ⟨t,ht,he⟩ := wordAt_surjective d w
    by_contra! all
    have e := no t (Nat.zero_le _) (by simpa using ht)
    simp [badAt, he, hw'.1, hw'.2, all] at e
  · intro ok t _ ht
    by_contra! e
    have z : 0 < weight (wordAt d t) ∧ weight (wordAt d t) < r ∧
      ∀ a : Fin c, passes (wordAt d t) (matrixAt c d j a) := by
      simpa [badAt] using e
    have hw : wordAt d t ∈ forbiddenSmall d r := by simp [forbiddenSmall, z.1,z.2.1]
    obtain ⟨a,no⟩ := ok _ hw
    exact no (z.2.2 a)

theorem searchRank_sound (c d r j : ℕ) (hj : searchRank c d r = some j) :
    j < 2^(c*d) ∧ good (forbiddenSmall d r) (matrixAt c d j) := by
  have h := ranked_hit _ _ _ _ hj
  exact ⟨by simpa using h.2.1,(ranked_good_spec c d r j).mp h.2.2.1⟩

theorem searchRank_complete (c d r : ℕ) (dp : 0<d)
    (hc : (forbiddenSmall d r).card < 2^c) :
    ∃ j, searchRank c d r = some j := by
  have ho (w : Word d) (hw : w ∈ forbiddenSmall d r) : ∃ i, w i = true := by
    have hp : 0 < weight w := (by simpa [forbiddenSmall] using hw : 0<weight w ∧ weight w<r).1
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  obtain ⟨Q,hQ⟩ := local_exists _ dp ho hc
  obtain ⟨j,hj,rw_⟩ := matrixAt_surjective c d Q
  cases h : searchRank c d r with
  | none =>
    have no := (ranked_none_iff _ _ _).mp h j (Nat.zero_le _) (by simpa using hj)
    have yes := (ranked_good_spec c d r j).mpr (rw_ ▸ hQ)
    simp [no] at yes
  | some j => exact ⟨j,rfl⟩

#print axioms ranked_none_iff
#print axioms ranked_hit
#print axioms ranked_good_spec
#print axioms searchRank_sound
#print axioms searchRank_complete
end ETHSharpOuter.BinaryLocal


