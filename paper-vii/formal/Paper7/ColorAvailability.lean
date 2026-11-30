import Paper7.ColorCloned

/-! Zero/one availability is imposed by actual negative tuple-flag pins.
Every allowed coloring has one extension, including all clone variables. -/

namespace Paper7.ColorCNF

open ColorFlags DefinitionalCNF
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]
variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) {q b : ℕ} (code : Fin q → Word b)

noncomputable def unavailablePins (a : Raw d q → Bool) : CNF (Vars d port code) :=
  (Finset.univ.filter (fun t => a t=false)).toList.map
    (fun t => [(.inr ((compile d port code).tableFlag t),false)])

def Allowed (a : Raw d q → Bool) (α : E → Fin q) : Prop :=
  ∀ v, a ⟨v,fun i => α (port v i)⟩=true

noncomputable def available (a : Raw d q → Bool) : CNF (Vars d port code) :=
  formula d port code++unavailablePins d port code a

theorem unavailable_value (a : Raw d q → Bool) (y : Vars d port code → Bool) :
    Holds (unavailablePins d port code a) y ↔
      ∀ t, a t=false → y (.inr ((compile d port code).tableFlag t))=false := by
  have hh (t : Raw d q) : clauseValue y [(.inr ((compile d port code).tableFlag t),false)]=true ↔
      y (.inr ((compile d port code).tableFlag t))=false := by
    cases h : y (.inr ((compile d port code).tableFlag t)) <;> simp [clauseValue,literalValue,h]
  simp only [unavailablePins,Holds,List.forall_mem_map,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and,hh]

theorem unavailable_canonical (hc : Function.Injective code) (a : Raw d q → Bool)
    (α : E → Fin q) :
    Holds (unavailablePins d port code a)
      (canonical d port code (fun ij => code (α ij.1) ij.2)) ↔ Allowed d port a α := by
  rw [unavailable_value]
  constructor
  · intro h v
    by_contra hn
    have ha := Bool.eq_false_iff.mpr hn
    have he := h ⟨v,fun i => α (port v i)⟩ ha
    have ht := (canonical_flag d port code hc α ⟨v,fun i => α (port v i)⟩).mpr rfl
    rw [he] at ht
    contradiction
  · intro h t ht
    apply Bool.eq_false_iff.mpr
    intro hf
    have he := (canonical_flag d port code hc α t).mp hf
    have hh := h t.1
    rw [← he] at hh
    rw [ht] at hh
    contradiction

noncomputable def availableEquiv (hc : Function.Injective code) (a : Raw d q → Bool) :
    {y : Vars d port code → Bool // Holds (available d port code a) y} ≃
      {α : E → Fin q // Allowed d port a α} where
  toFun y := by
    let yy : {y : Vars d port code → Bool // Holds (formula d port code) y} :=
      ⟨y.val,(holds_append _ _ _).mp y.property |>.1⟩
    let α := solutionEquiv d port code hc yy
    refine ⟨α,(unavailable_canonical d port code hc a α).mp ?_⟩
    have he := congrArg Subtype.val ((solutionEquiv d port code hc).symm_apply_apply yy)
    change canonical d port code (fun ij => code (α ij.1) ij.2)=y.val at he
    rw [he]
    exact (holds_append _ _ _).mp y.property |>.2
  invFun α := ⟨canonical d port code (fun ij => code (α.val ij.1) ij.2),by
    apply (holds_append _ _ _).mpr
    exact ⟨((solutionEquiv d port code hc).symm α.val).property,
      (unavailable_canonical d port code hc a α.val).mpr α.property⟩⟩
  left_inv y := by
    apply Subtype.ext
    exact congrArg (fun z : {z : Vars d port code → Bool // Holds (formula d port code) z} => z.val)
      ((solutionEquiv d port code hc).symm_apply_apply
      ⟨y.val,(holds_append _ _ _).mp y.property |>.1⟩)
  right_inv α := by
    apply Subtype.ext
    exact (solutionEquiv d port code hc).apply_symm_apply α.val

theorem available_count (hc : Function.Injective code) (a : Raw d q → Bool) :
    Nat.card {y : CNFCloning.Clone (available d port code a) → Bool //
      Holds (CNFCloning.encode (available d port code a)) y}=
      Nat.card {α : E → Fin q // Allowed d port a α} := by
  rw [CNFCloning.parsimonious]
  exact Nat.card_congr (availableEquiv d port code hc a)

theorem available_size (a : Raw d q → Bool) :
    (available d port code a).length≤(formula d port code).length+entries d q ∧
    (∀ c∈available d port code a,c.length≤3) := by
  constructor
  · simp only [available,List.length_append,unavailablePins,List.length_map,Finset.length_toList]
    have hh := Finset.card_filter_le (s:=Finset.univ) (fun t : Raw d q => a t=false)
    have he : Fintype.card (Raw d q)=entries d q := by simp [Raw,entries,Fintype.card_sigma]
    simp only [Finset.card_univ,he] at hh
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact (formula_size d port code).2 c hc
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
      simp

#print axioms unavailable_canonical
#print axioms availableEquiv
#print axioms available_count
#print axioms available_size

end Paper7.ColorCNF
