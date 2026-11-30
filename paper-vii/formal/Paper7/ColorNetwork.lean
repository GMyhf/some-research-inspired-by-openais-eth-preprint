import Paper7.ColorPrefix

/-! An arbitrary finite colored table network has its exact Boolean
factor translation. Invalid edge words are killed at a real incidence. -/

namespace Paper7.ColorNetwork

open scoped BigOperators Classical
open TreeDescent MvPolynomial BooleanSection

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {R : Type} [CommRing R] {q b : ℕ}

abbrev Word (b : ℕ) := Fin b → Bool

variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) (code : Fin q → Word b)
variable (X : ∀ v, (Fin (d v) → Fin q) → R)

noncomputable def factor (v : V) (z : E → Word b) : R :=
  ∑ σ : Fin (d v) → Fin q, X v σ*∏ i, if code (σ i)=z (port v i) then 1 else 0

noncomputable def contraction : R := ∑ α : E → Fin q, ∏ v, X v (fun i => α (port v i))

noncomputable def booleanSum : R := ∑ z : E → Word b, ∏ v, factor d port code X v z

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem encoded_factor (hc : Function.Injective code) (α : E → Fin q) (v : V) :
    factor d port code X v (fun e => code (α e))=X v (fun i => α (port v i)) := by
  unfold factor
  have hp (σ : Fin (d v) → Fin q) :
      (∏ i : Fin (d v), if code (σ i)=code (α (port v i)) then (1:R) else 0)=
        if σ=(fun i => α (port v i)) then 1 else 0 := by
    by_cases he : σ=(fun i => α (port v i))
    · subst σ; simp
    · rw [if_neg he]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_neg (fun h => hi (hc h))]
  simp_rw [hp]
  simp

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem invalid_factor (v : V) (i : Fin (d v)) (z : E → Word b)
    (hz : ∀ a : Fin q, code a≠z (port v i)) : factor d port code X v z=0 := by
  unfold factor
  apply Finset.sum_eq_zero
  intro σ _
  have hp : (∏ j : Fin (d v), if code (σ j)=z (port v j) then (1:R) else 0)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (hz (σ i)))
  rw [hp,mul_zero]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem encode_injective (hc : Function.Injective code) :
    Function.Injective (fun α : E → Fin q => fun e => code (α e)) := by
  intro a c h
  funext e
  exact hc (congrFun h e)

omit [DecidableEq V] [DecidableEq E] in
theorem invalid_product (covers : ∀ e, ∃ v i, port v i=e) (z : E → Word b)
    (hz : ¬ ∃ α : E → Fin q, (fun e => code (α e))=z) :
    (∏ v, factor d port code X v z)=0 := by
  have hn : ∃ e, ∀ a : Fin q, code a≠z e := by
    by_contra h
    have hh : ∀ e, ∃ a : Fin q, code a=z e := by
      simpa only [not_exists,not_forall,not_not] using h
    choose α hα using hh
    exact hz ⟨α,funext hα⟩
  obtain ⟨e,he⟩ := hn
  obtain ⟨v,i,rfl⟩ := covers e
  exact Finset.prod_eq_zero (Finset.mem_univ v) (invalid_factor d port code X v i z he)

omit [DecidableEq V] in
theorem exact_sum (hc : Function.Injective code) (covers : ∀ e, ∃ v i, port v i=e) :
    booleanSum d port code X=contraction d port X := by
  let enc : (E → Fin q) → (E → Word b) := fun α e => code (α e)
  let A : Finset (E → Word b) := Finset.univ.image enc
  have hs : (∑ z∈A, ∏ v, factor d port code X v z)=booleanSum d port code X := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro z _ hz
    apply invalid_product d port code X covers z
    intro he
    exact hz (by simpa [A,enc] using he)
  rw [← hs]
  change (∑ z∈Finset.univ.image enc, ∏ v, factor d port code X v z)=_
  rw [Finset.sum_image (fun _ _ _ _ h => encode_injective code hc h)]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.prod_congr rfl
  intro v _
  exact encoded_factor d port code X hc α v

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem actual_local_circuit (v : V) (z : E → Word b) :
    (ColorPrefix.localCircuit (R:=R) (d v) b q code).evalMap (RingHom.id R)
      (Sum.elim (fun ij => bitValue (z (port v ij.1) ij.2)) (X v)) ()=
      factor d port code X v z := by
  rw [ColorPrefix.local_value]
  unfold factor
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (X v σ*·)
  apply Finset.prod_congr rfl
  intro i _
  have hh := BooleanSection.eval_selector (R:=R) (code (σ i)) (z (port v i))
  change eval (fun j => bitValue (z (port v i) j)) (selector (code (σ i)))=_ at hh
  simpa [selector,apply_ite] using hh

omit [DecidableEq V] in
theorem factor_compiler_exact (hc : Function.Injective code) (covers : ∀ e, ∃ v i, port v i=e) :
    (∑ z : E → Word b, ∏ v,
      (ColorPrefix.localCircuit (R:=R) (d v) b q code).evalMap (RingHom.id R)
        (Sum.elim (fun ij => bitValue (z (port v ij.1) ij.2)) (X v)) ())=
      contraction d port X := by
  simp_rw [actual_local_circuit]
  exact exact_sum d port code X hc covers

#print axioms encoded_factor
#print axioms invalid_product
#print axioms exact_sum
#print axioms actual_local_circuit
#print axioms factor_compiler_exact

end Paper7.ColorNetwork
