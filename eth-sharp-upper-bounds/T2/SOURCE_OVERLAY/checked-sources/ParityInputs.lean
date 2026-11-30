import CompactParityCount

/-!
# Right-hand sides and partial assignment of the listed parity query

The constant-1 monomial has empty scope. Appending it changes the
equation parity but does not change any incidence degree. Substitution
uses all disjoint high-incidence branches independently.
-/
namespace SharpETH.Compact
variable {V : Type} [DecidableEq V]

def withRhs (rhs : Bool) (terms : List (Finset V)) : List (Finset V) :=
  if rhs then ∅::terms else terms

theorem withRhs_count (rhs : Bool) (terms : List (Finset V)) (A : Finset V) :
    monomialCount (withRhs rhs terms) A =
      monomialCount terms A + rhs.toNat := by
  cases rhs <;> simp [withRhs,monomialCount,Nat.add_comm]

theorem withRhs_even (rhs : Bool) (terms : List (Finset V)) (A : Finset V) :
    (2:ℤ) ∣ (monomialCount (withRhs rhs terms) A : ℤ) ↔
      monomialCount terms A % 2 = rhs.toNat := by
  rw [withRhs_count]
  change ((2:ℕ):ℤ) ∣ ((monomialCount terms A + rhs.toNat : ℕ):ℤ) ↔ _
  rw [Int.ofNat_dvd]
  rw [Nat.dvd_iff_mod_eq_zero]
  cases rhs
  · simp
  · change (monomialCount terms A + 1) % 2 = 0 ↔ monomialCount terms A % 2 = 1
    omega

omit [DecidableEq V] in
theorem withRhs_degree (rhs : Bool) (terms : List (Finset V)) (k : ℕ)
    (hk : ∀ S ∈ terms, S.card ≤ k) :
    ∀ S ∈ withRhs rhs terms, S.card ≤ k := by
  cases rhs
  · simpa [withRhs] using hk
  · intro S hS
    simp only [withRhs, if_true, List.mem_cons] at hS
    rcases hS with rfl | hn
    · simp
    · exact hk _ hn

def restrictTerms (terms : List (Finset V)) (T F : Finset V) : List (Finset V) :=
  (terms.filter (fun S => decide (Disjoint S F))).map (fun S => S \ T)

private theorem term_match_substitution (S T F A : Finset V)
    (hTF : Disjoint T F) (hAF : Disjoint A F) :
    S ⊆ A ∪ T ↔ Disjoint S F ∧ S \ T ⊆ A := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hf
      rcases Finset.mem_union.mp (h hv) with ha|ht
      · exact Finset.disjoint_left.mp hAF ha hf
      · exact Finset.disjoint_left.mp hTF ht hf
    · intro v hv
      have h' := Finset.mem_sdiff.mp hv
      exact (Finset.mem_union.mp (h h'.1)).resolve_right h'.2
  · intro h v hv
    by_cases ht : v ∈ T
    · exact Finset.mem_union_right _ ht
    · exact Finset.mem_union_left _ (h.2 (Finset.mem_sdiff.mpr ⟨hv,ht⟩))

theorem restrictTerms_count (terms : List (Finset V)) (T F A : Finset V)
    (hTF : Disjoint T F) (hAF : Disjoint A F) :
    monomialCount (restrictTerms terms T F) A = monomialCount terms (A ∪ T) := by
  induction terms with
  | nil => rfl
  | cons S terms ih =>
    have h := term_match_substitution S T F A hTF hAF
    by_cases hs : Disjoint S F <;> by_cases ht : S \ T ⊆ A
    · have hb : S ⊆ A ∪ T := h.mpr ⟨hs,ht⟩
      simpa [restrictTerms,monomialCount,hs,ht,hb] using ih
    · have hb : ¬ S ⊆ A ∪ T := fun hh => ht (h.mp hh).2
      simpa [restrictTerms,monomialCount,hs,ht,hb] using ih
    · have hb : ¬ S ⊆ A ∪ T := fun hh => hs (h.mp hh).1
      simpa [restrictTerms,monomialCount,hs,hb] using ih
    · have hb : ¬ S ⊆ A ∪ T := fun hh => hs (h.mp hh).1
      simpa [restrictTerms,monomialCount,hs,hb] using ih

#print axioms withRhs_count
#print axioms withRhs_even
#print axioms withRhs_degree
#print axioms restrictTerms_count
end SharpETH.Compact



