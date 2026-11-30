import Mathlib.Tactic

namespace ETHSharpOuter.SparseDfs

def LegalFuel (D : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (·≤·) ∧ xs.tail.Pairwise (·<·) ∧ ∀ a∈xs,a≤D

theorem root_fuel (D : ℕ) : LegalFuel D [D] := by simp [LegalFuel]

theorem pop_fuel (D d : ℕ) (xs : List ℕ) (good : LegalFuel D (d::xs)) : LegalFuel D xs := by
  rcases good with ⟨h₁,h₂,h₃⟩
  exact ⟨(List.pairwise_cons.mp h₁).2,h₂.tail,fun a ha=>h₃ a (List.mem_cons_of_mem d ha)⟩

theorem push_fuel (D d : ℕ) (xs : List ℕ) (good : LegalFuel D ((d+1)::xs)) :
    LegalFuel D (d::d::xs) := by
  rcases good with ⟨old,strict,b⟩
  have smaller : ∀ a∈xs, d<a := fun a ha=>Nat.lt_of_succ_le ((List.pairwise_cons.mp old).1 a ha)
  have sorted_ : (d::xs).Pairwise (·≤·) :=
    List.pairwise_cons.mpr ⟨fun a ha=>(smaller a ha).le,(List.pairwise_cons.mp old).2⟩
  refine ⟨List.pairwise_cons.mpr ⟨?_,sorted_⟩,List.pairwise_cons.mpr ⟨smaller,strict⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_rfl
    · exact (smaller a ha).le
  · intro a ha
    rw [List.mem_cons,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact Nat.le_of_succ_le (b _ (by simp))
    · exact Nat.le_of_succ_le (b _ (by simp))
    · exact b a (by simp [ha])

theorem fuel_stack_bound (D : ℕ) (xs : List ℕ) (cert : LegalFuel D xs) : xs.length≤D+2 := by
  classical
  have distinct : xs.tail.Nodup := cert.2.1.imp (fun a=>ne_of_lt a)
  have fits : xs.tail.toFinset ⊆ Finset.range (D+1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cert.2.2 a
      ((List.tail_subset xs) (List.mem_toFinset.mp ha))))
  have card := Finset.card_le_card fits
  rw [List.toFinset_card_of_nodup distinct,Finset.card_range] at card
  cases xs with
  | nil => simp
  | cons d xs =>
    change xs.length≤D+1 at card
    simp only [List.length_cons]
    omega

#print axioms root_fuel
#print axioms pop_fuel
#print axioms push_fuel
#print axioms fuel_stack_bound
end ETHSharpOuter.SparseDfs

