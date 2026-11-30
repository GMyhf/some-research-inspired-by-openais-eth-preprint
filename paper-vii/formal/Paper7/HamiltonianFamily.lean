import Paper7.HamiltonianPolynomial

/-! The equal-size family in the soft-polynomial counterexample is the
actual family of Hamiltonian edge sets, with no duplicate multiplicities. -/

namespace Paper7.HamiltonianFamily

open MatchingPermutation HamiltonianWitness
open scoped BigOperators

variable {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}

def selected (z : E → Bool) : Finset E := Finset.univ.filter (fun e => z e=true)

omit [DecidableEq E] in
theorem selected_injective : Function.Injective (selected (E:=E)) := by
  intro x y h
  funext e
  apply Bool.eq_iff_iff.mpr
  have hh := congrArg (fun s : Finset E => e∈s) h
  simpa only [selected,Finset.mem_filter,Finset.mem_univ,true_and] using Iff.of_eq hh

noncomputable def chosenEquiv (src dst : E → Fin N) (z : E → Bool) (hz : Cover src dst z) :
    Fin N ≃ {e : E // e∈selected z} where
  toFun v := ⟨chosen src dst z hz v,by simp [selected,(chosen_spec src dst z hz v).2]⟩
  invFun e := src e.val
  left_inv v := (chosen_spec src dst z hz v).1
  right_inv e := by
    apply Subtype.ext
    exact (chosen_unique src dst z hz (src e.val) e.val
      ⟨rfl,(Finset.mem_filter.mp e.property).2⟩).symm

omit [DecidableEq E] in
theorem selected_card (src dst : E → Fin N) (z : E → Bool) (hz : Cover src dst z) :
    (selected z).card=N := by
  simpa using (Fintype.card_congr (chosenEquiv src dst z hz)).symm

noncomputable def family (src dst : E → Fin N) : Finset (Finset E) :=
  Finset.univ.image (fun z : CycleSet src dst => selected z.val.val)

theorem member_iff (src dst : E → Fin N) (c : Finset E) :
    c∈family src dst ↔ ∃ z : CycleSet src dst, selected z.val.val=c := by
  classical
  simp [family]

theorem family_card (src dst : E → Fin N) (c : Finset E) (hc : c∈family src dst) : c.card=N := by
  obtain ⟨z,rfl⟩ := (member_iff src dst c).mp hc
  exact selected_card src dst z.val.val z.val.property

omit [DecidableEq E] in
theorem cycle_selected_injective (src dst : E → Fin N) :
    Function.Injective (fun z : CycleSet src dst => selected z.val.val) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact selected_injective he

variable {R : Type*} [CommSemiring R]

theorem sum_family (src dst : E → Fin N) (w : Finset E → R) :
    (∑ c∈family src dst, w c)=∑ z : CycleSet src dst, w (selected z.val.val) := by
  classical
  exact Finset.sum_image (fun _ _ _ _ he => cycle_selected_injective src dst he)

theorem family_polynomial (src dst : E → Fin N) (X : E → R) :
    (∑ c∈family src dst, ∏ e∈c, X e)=
      ∑ z : CycleSet src dst, ∏ e, if z.val.val e then X e else 1 := by
  classical
  rw [sum_family]
  apply Finset.sum_congr rfl
  intro z _
  simp only [selected,Finset.prod_filter]

theorem actual_graph (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) :
    (∑ c∈family (PermanentEncoding.src G) (PermanentEncoding.dst G), ∏ e∈c, X e.val)=
      HamiltonianPolynomial.polynomial G X := by
  rw [family_polynomial,HamiltonianPolynomial.cycle_sum]

#print axioms selected_injective
#print axioms selected_card
#print axioms family_card
#print axioms family_polynomial
#print axioms actual_graph

end Paper7.HamiltonianFamily
