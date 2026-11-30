import BinaryTrialSemantics
import BinaryNoHit

namespace ETHSharpOuter.Greedy
open scoped BigOperators

abbrev MissKeys {m p : ℕ} (v : Fin m → Bool) := {q : Fin p → Fin m // ∀ j, v (q j) = false}

def missKeyEquiv {m p : ℕ} (v : Fin m → Bool) :
    MissKeys (p:=p) v ≃ (Fin p → {i : Fin m // v i = false}) where
  toFun q j := ⟨q.val j,q.property j⟩
  invFun q := ⟨fun j => (q j).val, fun j => (q j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem miss_count_formula {m p : ℕ} (v : Fin m → Bool) :
    Fintype.card (MissKeys (p:=p) v) = (m - Fintype.card {i : Fin m // v i = true})^p := by
  have e := Fintype.card_congr (missKeyEquiv (p:=p) v)
  have q := Fintype.card_congr (Equiv.sumCompl (fun i : Fin m => v i = true))
  rw [Fintype.card_sum, Fintype.card_fin] at q
  have q' : Fintype.card {i : Fin m // ¬ v i = true} =
      Fintype.card {i : Fin m // v i = false} := by
    apply Fintype.card_congr
    refine ⟨fun i => ⟨i.val,?_⟩, fun i => ⟨i.val,?_⟩, fun _ => rfl, fun _ => rfl⟩
    · cases h : v i.val
      · rfl
      · exact (i.property h).elim
    · rw [i.property]; decide
  rw [q'] at q
  rw [e]
  simp only [Fintype.card_fun, Fintype.card_fin]
  congr 1
  omega

theorem hit_count_at_least_half {m p : ℕ} (v : Fin m → Bool) (pp : 0<p)
    (large : m ≤ p * Fintype.card {i : Fin m // v i = true}) :
    m^p ≤ 2 * Fintype.card {q : Fin p → Fin m // ¬ ∀j, v (q j) = false} := by
  have cut := Fintype.card_congr (Equiv.sumCompl (fun q : Fin p → Fin m => ∀ j, v (q j) = false))
  have ev : Fintype.card (Fin p → Fin m) = m^p := by simp
  rw [Fintype.card_sum,ev] at cut
  have h := miss_count_formula (p:=p) v
  have le : Fintype.card {i : Fin m // v i = true} ≤ m := by
    simpa using (Fintype.card_le_of_injective (fun i : {i : Fin m // v i = true} => i.val) Subtype.val_injective)
  have q := missing_lists_at_most_half m (Fintype.card {i : Fin m // v i = true}) p le pp large
  change Fintype.card (MissKeys (p:=p) v) +
    Fintype.card {q : Fin p → Fin m // ¬ ∀j, v (q j) = false} = m^p at cut
  omega

/-- Number of rejected slots at fixed indices. -/
theorem reject_coefficients {m p : ℕ} (v : Fin m → Bool) (q : Fin p → Fin m)
    (hh : ¬ ∀j, v (q j) = false) :
    2 * Fintype.card {c : Fin p → Bool // ¬ rowPass v (coefficientTrial q c)} = 2^p := by
  have hit : ∃ j, v (q j) = true := by
    by_contra! no
    exact hh (fun j => by cases nt : v (q j) <;> simp_all)
  obtain ⟨j,hj⟩ := hit
  have pair := Fintype.card_congr (passingEquivRejecting v q j hj)
  rw [←pair]
  exact exact_half_coefficients v q j hj

/-- At least a quarter of the actual binary list trials reject a nonsatisfying
assignment that survived the initial code's support guarantee. -/
theorem reject_trials_at_least_quarter {m p : ℕ} (v : Fin m → Bool) (pp : 0<p)
    (large : m ≤ p * Fintype.card {i : Fin m // v i = true}) :
    (2*m)^p ≤ 4 * Fintype.card {a : Trial m p // ¬ rowPass v a} := by
  classical
  let Hit := {q : Fin p → Fin m // ¬ ∀j, v (q j) = false}
  let C (q : Hit) := {c : Fin p → Bool // ¬ rowPass v (coefficientTrial q.val c)}
  have hinj : Function.Injective (fun z : Σ q : Hit, C q =>
      (⟨coefficientTrial z.1.val z.2.val,z.2.property⟩ : {a : Trial m p // ¬ rowPass v a})) := by
    rintro ⟨x,c⟩ ⟨y,d⟩ he
    have eq_ : coefficientTrial x.val c.val = coefficientTrial y.val d.val := congrArg Subtype.val he
    have k : x=y := by apply Subtype.ext; funext j; exact congrArg Prod.fst (congrFun eq_ j)
    subst y
    have cc : c=d := by apply Subtype.ext; funext j; exact congrArg Prod.snd (congrFun eq_ j)
    subst d
    rfl
  have card := Fintype.card_le_of_injective _ hinj
  have count : 2 * Fintype.card (Σ q : Hit, C q) = Fintype.card Hit * 2^p := by
    rw [Fintype.card_sigma, Finset.mul_sum]
    simp_rw [fun q : Hit => show 2 * Fintype.card (C q) = 2^p from reject_coefficients v q.val q.property]
    simp
  have half : m^p ≤ 2 * Fintype.card Hit := hit_count_at_least_half v pp large
  calc
    _ = m^p*2^p := by rw [mul_pow,Nat.mul_comm]
    _ ≤ (2*Fintype.card Hit)*2^p := Nat.mul_le_mul_right (2^p) half
    _ = 4 * Fintype.card (Σ q : Hit, C q) := by rw [mul_assoc,←count]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ card

#print axioms miss_count_formula
#print axioms hit_count_at_least_half
#print axioms reject_coefficients
#print axioms reject_trials_at_least_quarter

end ETHSharpOuter.Greedy


