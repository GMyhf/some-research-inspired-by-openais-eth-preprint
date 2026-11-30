import Paper7.ColorFlags
import Paper7.WeightedInjection
import Paper7.CNFCloningMarked

/-! The fixed width-three colored-table CNF, including invalid color
rejection, genuinely unique gate extensions and literal-table ownership. -/

namespace Paper7.ColorCNF

open ColorFlags SharedCircuit DefinitionalCNF
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]
variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) {q b : ℕ} (code : Fin q → Word b)

abbrev Vars := Input E b ⊕ Fin (compile d port code).length

def Valid (x : Input E b → Bool) : Prop := ∀ e, ∃ a, code a=(fun j => x (e,j))

noncomputable def invalid : Finset (E × Word b) :=
  Finset.univ.filter (fun a => ¬ ∃ c, code c=a.2)

noncomputable def pins : CNF (Vars d port code) :=
  (invalid (E:=E) code).toList.map (fun a => [(.inr ((compile d port code).wordFlag a),false)])

noncomputable def formula : CNF (Vars d port code) :=
  TruthCNF.encode (compile d port code).body++pins d port code

theorem pins_value (y : Vars d port code → Bool) :
    Holds (pins d port code) y ↔
      ∀ e a, (¬ ∃ c, code c=a) → y (.inr ((compile d port code).wordFlag (e,a)))=false := by
  have hh (a : E × Word b) : clauseValue y [(.inr ((compile d port code).wordFlag a),false)]=true ↔
      y (.inr ((compile d port code).wordFlag a))=false := by
    cases h : y (.inr ((compile d port code).wordFlag a)) <;> simp [clauseValue,literalValue,h]
  simp only [pins,Holds,List.forall_mem_map,Finset.mem_toList,invalid,
    Finset.mem_filter,Finset.mem_univ,true_and,hh,Prod.forall]

theorem characterization (x : Input E b → Bool) (w : Fin (compile d port code).length → Bool) :
    Holds (formula d port code) (Sum.elim x w) ↔
      w=(compile d port code).body.run (TruthCNF.Gate.value x) ∧ Valid code x := by
  rw [formula,holds_append,TruthCNF.unique_extension,pins_value]
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    intro e
    by_contra he
    have hh := h e (fun j => x (e,j)) he
    have ht := (word_value d port code x e (fun j => x (e,j))).mpr rfl
    simp only [Sum.elim_inr] at hh
    rw [hh] at ht
    contradiction
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    intro e a ha
    change (compile d port code).body.run (TruthCNF.Gate.value x) _=false
    apply Bool.eq_false_iff.mpr
    intro ht
    have he := (word_value d port code x e a).mp ht
    obtain ⟨c,hc⟩ := h e
    exact ha ⟨c,hc.trans he.symm⟩

noncomputable def canonical (x : Input E b → Bool) : Vars d port code → Bool :=
  Sum.elim x ((compile d port code).body.run (TruthCNF.Gate.value x))

theorem model (y : Vars d port code → Bool) (hy : Holds (formula d port code) y) :
    y=canonical d port code (fun i => y (.inl i)) ∧ Valid code (fun i => y (.inl i)) := by
  have he : Sum.elim (fun i => y (.inl i)) (fun j => y (.inr j))=y := by
    funext a; cases a <;> rfl
  obtain ⟨hw,hv⟩ := (characterization d port code _ _).mp (he ▸ hy)
  refine ⟨?_,hv⟩
  rw [← he,hw]
  rfl

noncomputable def modelEquiv :
    {y : Vars d port code → Bool // Holds (formula d port code) y} ≃
      {x : Input E b → Bool // Valid code x} where
  toFun y := ⟨fun i => y.val (.inl i),(model d port code y.val y.property).2⟩
  invFun x := ⟨canonical d port code x.val,(characterization d port code _ _).mpr ⟨rfl,x.property⟩⟩
  left_inv y := Subtype.ext (model d port code y.val y.property).1.symm
  right_inv _ := rfl

noncomputable def dataEquiv (hc : Function.Injective code) :
    {x : Input E b → Bool // Valid code x} ≃ (E → Fin q) where
  toFun x := fun e => (x.property e).choose
  invFun α := ⟨fun ij => code (α ij.1) ij.2,fun e => ⟨α e,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext ij
    exact congrFun (x.property ij.1).choose_spec ij.2
  right_inv α := by
    funext e
    apply hc
    exact (show ∃ a, code a=code (α e) from ⟨α e,rfl⟩).choose_spec

noncomputable def solutionEquiv (hc : Function.Injective code) :
    {y : Vars d port code → Bool // Holds (formula d port code) y} ≃ (E → Fin q) :=
  (modelEquiv d port code).trans (dataEquiv code hc)

theorem exact_count (hc : Function.Injective code) :
    Nat.card {y : Vars d port code → Bool // Holds (formula d port code) y}=q^Fintype.card E := by
  rw [Nat.card_congr (solutionEquiv d port code hc),Nat.card_eq_fintype_card]
  simp

theorem formula_size : (formula d port code).length≤
    4*(compile d port code).length+Fintype.card E*2^b ∧
    (∀ c∈formula d port code, c.length≤3) := by
  have hp : (pins d port code).length≤Fintype.card E*2^b := by
    simp only [pins,List.length_map,Finset.length_toList,invalid]
    have hh := Finset.card_filter_le (s:=Finset.univ) (fun a : E × Word b => ¬ ∃ c, code c=a.2)
    simpa [Fintype.card_fun,Fintype.card_prod] using hh
  constructor
  · have hh := TruthCNF.clause_count (compile d port code).body
    simp only [formula,List.length_append]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact TruthCNF.clause_width _ c hc
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
      simp

theorem canonical_flag (hc : Function.Injective code) (α : E → Fin q) (t : Raw d q) :
    canonical d port code (fun ij => code (α ij.1) ij.2) (.inr ((compile d port code).tableFlag t))=true ↔
      t.2=(fun i => α (port t.1 i)) := by
  rw [canonical,Sum.elim_inr,tuple_value_actual]
  simp only [hc.eq_iff,funext_iff]

variable {R : Type*} [CommSemiring R]

noncomputable def literalWeights (X : Raw d q → R) : Vars d port code → Bool → R :=
  WeightedInjection.weights (fun t => Sum.inr ((compile d port code).tableFlag t)) X

theorem weight_of_coloring (hc : Function.Injective code) (X : Raw d q → R) (α : E → Fin q) :
    (∏ v : Vars d port code, literalWeights d port code X v
      (canonical d port code (fun ij => code (α ij.1) ij.2) v))=
      ∏ v, X ⟨v,fun i => α (port v i)⟩ := by
  rw [literalWeights,WeightedInjection.product]
  · rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro v _
    have hh (σ : Fin (d v) → Fin q) := canonical_flag d port code hc α ⟨v,σ⟩
    simp_rw [hh]
    simp
  · exact Sum.inr_injective.comp (flags_injective d port code)

noncomputable instance modelsFintype :
    Fintype {y : Vars d port code → Bool // Holds (formula d port code) y} := Fintype.ofFinite _

theorem weighted_polynomial (hc : Function.Injective code) (X : Raw d q → R) :
    (∑ y : {y : Vars d port code → Bool // Holds (formula d port code) y},
      ∏ v : Vars d port code, literalWeights d port code X v (y.val v))=
      ∑ α : E → Fin q, ∏ v, X ⟨v,fun i => α (port v i)⟩ := by
  rw [← Equiv.sum_comp (solutionEquiv d port code hc).symm
    (fun y => ∏ v, literalWeights d port code X v (y.val v))]
  apply Finset.sum_congr rfl
  intro α _
  exact weight_of_coloring d port code hc X α

#print axioms characterization
#print axioms solutionEquiv
#print axioms exact_count
#print axioms formula_size
#print axioms canonical_flag
#print axioms weight_of_coloring
#print axioms weighted_polynomial

end Paper7.ColorCNF
