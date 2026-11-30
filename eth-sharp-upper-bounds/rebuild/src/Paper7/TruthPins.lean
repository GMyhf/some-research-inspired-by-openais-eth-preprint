import Paper7.MatchingCircuit
import Paper7.HamiltonianSoft

/-! Hard pins of an actual shared verifier have exactly its zero/one
acceptance count. Pins are unit clauses on a fixed formula skeleton. -/

namespace Paper7.TruthPins

open SharedCircuit TruthComposition DefinitionalCNF
open scoped BigOperators Classical

variable {I : Type} [Fintype I]

noncomputable def pins (n : ℕ) (x : I → Bool) : CNF (I ⊕ Fin n) :=
  Finset.univ.toList.map (fun i => [(.inl i,x i)])

theorem pin_value (n : ℕ) (x : I → Bool) (y : I ⊕ Fin n → Bool) :
    Holds (pins n x) y ↔ (fun i => y (.inl i))=x := by
  have hv (i : I) : clauseValue y [(.inl i,x i)]=true ↔ y (.inl i)=x i := by
    cases x i <;> simp [clauseValue,literalValue]
  simp only [pins,Holds,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
    forall_const,hv,funext_iff]

noncomputable def formula (c : Circuit I) (x : I → Bool) : CNF (I ⊕ Fin c.length) :=
  TruthCNF.withOutput c.body c.output ++ pins c.length x

def canonical (c : Circuit I) (x : I → Bool) : I ⊕ Fin c.length → Bool :=
  Sum.elim x (c.body.run (TruthCNF.Gate.value x))

theorem formula_iff (c : Circuit I) (x : I → Bool) (y : I ⊕ Fin c.length → Bool) :
    Holds (formula c x) y ↔ y=canonical c x ∧ c.eval x=true := by
  rw [formula,holds_append,pin_value]
  have he : Sum.elim (fun i => y (.inl i)) (fun j => y (.inr j))=y := by
    funext a
    cases a <;> rfl
  constructor
  · rintro ⟨h,hx⟩
    have hz := (TruthCNF.output_characterization c.body c.output _ _).mp (he ▸ h)
    rw [hx] at hz
    refine ⟨?_,hz.2⟩
    rw [← he,hx,hz.1]
    rfl
  · rintro ⟨rfl,h⟩
    exact ⟨(TruthCNF.output_characterization c.body c.output x _).mpr ⟨rfl,h⟩,rfl⟩

theorem exact_count (c : Circuit I) (x : I → Bool) :
    Nat.card {y : I ⊕ Fin c.length → Bool // Holds (formula c x) y}=
      if c.eval x then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [formula_iff]
  cases c.eval x
  · simp
  · simp only [and_true,ite_true]
    have he : (Finset.univ.filter (fun y : I ⊕ Fin c.length → Bool => y=canonical c x))=
        {canonical c x} := by
      ext y
      simp
    rw [he,Finset.card_singleton]

theorem formula_size (c : Circuit I) (x : I → Bool) :
    (formula c x).length≤4*c.length+1+Fintype.card I ∧
      ∀ d∈formula c x, d.length≤3 := by
  have hs := TruthCNF.output_size c.body c.output
  constructor
  · simpa only [formula,List.length_append,pins,List.length_map,Finset.length_toList,
      Finset.card_univ] using Nat.add_le_add_right hs.1 (Fintype.card I)
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hs.2 d hd
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp

variable {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}

theorem hamiltonian_accepts (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (z : E → Bool) :
    (MatchingCircuit.hamiltonian src out incoming root).eval z=true ↔
      HamiltonianFamily.selected z∈HamiltonianFamily.family src dst := by
  rw [MatchingCircuit.hamiltonian_correct src dst out incoming hout hin root z,
    HamiltonianFamily.member_iff]
  constructor
  · rintro ⟨hz,hc⟩
    exact ⟨⟨⟨z,hz⟩,hc⟩,rfl⟩
  · rintro ⟨w,hw⟩
    have he := HamiltonianFamily.selected_injective hw
    subst z
    exact ⟨w.val.property,w.property⟩

theorem hamiltonian_pinned_count (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (z : E → Bool) :
    Nat.card {y : E ⊕ Fin (MatchingCircuit.hamiltonian src out incoming root).length → Bool //
      Holds (formula (MatchingCircuit.hamiltonian src out incoming root) z) y}=
      if HamiltonianFamily.selected z∈HamiltonianFamily.family src dst then 1 else 0 := by
  rw [exact_count]
  simp only [hamiltonian_accepts src dst out incoming hout hin root z]

theorem same_boolean_interpolant {F : Type*} [Field F]
    (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (z : E → Bool) :
    (Nat.card {y : E ⊕ Fin (MatchingCircuit.hamiltonian src out incoming root).length → Bool //
      Holds (formula (MatchingCircuit.hamiltonian src out incoming root) z) y} : F)=
      MvPolynomial.eval (fun e => if z e then (1:F) else 0) (HamiltonianSoft.soft src dst) := by
  rw [hamiltonian_pinned_count src dst out incoming hout hin root z,HamiltonianSoft.boolean_value]
  split_ifs <;> simp

#print axioms formula_iff
#print axioms exact_count
#print axioms formula_size
#print axioms hamiltonian_pinned_count
#print axioms same_boolean_interpolant

end Paper7.TruthPins
