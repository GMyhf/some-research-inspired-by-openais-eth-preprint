import Paper7.NormalBarrierPrimes

/-! The modulus search carries the winning previously-read bucket row,
so each candidate is read exactly once, including the initial modulus. -/

namespace Paper7.NormalBarrier.Isolation
abbrev Row := ℕ×Finset ℕ
def scan (read:ℕ→Finset ℕ) : List ℕ→Row×ℕ
  | [] => ((2,read 2),1)
  | p::xs =>
    let (best,n) := scan read xs
    let here := read p
    (if best.2.card<here.card then (p,here) else best,n+1)

theorem scan_ok (read:ℕ→Finset ℕ) (xs:List ℕ) :
    let out := scan read xs
    out.1.1∈2::xs ∧ out.1.2=read out.1.1 ∧ out.2=xs.length+1 ∧
      ∀p∈2::xs,(read p).card≤out.1.2.card := by
  induction xs with
  | nil => simp [scan]
  | cons p xs ih =>
    obtain ⟨inc,hashed,price,maximal⟩ := ih
    dsimp only [scan]
    by_cases cmp:(scan read xs).1.2.card<(read p).card
    · rw [if_pos cmp]
      refine ⟨by simp, rfl,by simp [price],?_⟩
      intro q hq; simp only [List.mem_cons] at hq
      rcases hq with rfl|rfl|h
      · exact (maximal 2 (by simp)).trans cmp.le
      · rfl
      · exact (maximal q (by simp [h])).trans cmp.le
    · rw [if_neg cmp]
      refine ⟨?_,hashed,by simp [price],?_⟩
      · simpa [or_left_comm,or_assoc] using Or.inr (a := (scan read xs).1.1=p) (List.mem_cons.mp inc)
      · intro q hq; simp only [List.mem_cons] at hq
        rcases hq with rfl|rfl|h
        · exact maximal 2 (by simp)
        · exact le_of_not_gt cmp
        · exact maximal q (by simp [h])

def candidates (w t:ℕ) := (List.range (cap (w*t.choose 2+1)+1)).filter (fun p => decide p.Prime)

@[simp] theorem mem_candidates (w t p:ℕ) : p∈candidates w t↔p∈primes (cap (w*t.choose 2+1)) := by
  simp [candidates,primes]

theorem candidates_size (w t:ℕ) : (candidates w t).length≤cap (w*t.choose 2+1)+1 := by
  simpa [candidates] using List.length_filter_le (fun p:ℕ => decide p.Prime) (List.range (cap (w*t.choose 2+1)+1))

end Paper7.NormalBarrier.Isolation

#print axioms Paper7.NormalBarrier.Isolation.scan_ok
