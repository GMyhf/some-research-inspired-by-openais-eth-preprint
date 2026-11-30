import Paper7.GlobalParityModulusSamples

/-! Joint probability on actual independent binary coefficient words and four
pairs of point and mask words. Failed field construction rejects. At width
one no coefficient candidate is drawn. -/
namespace Paper7.GlobalParitySelectedFour
open Finset GlobalParityExactDegree GlobalParityModulusSelection GlobalParityModulusSamples
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
open scoped Classical BigOperators

def trials (n : ℕ) := if n=0 then 0 else 8*(n+1)
abbrev Draw (n : ℕ) := Fin (trials n) → Bits (n+1)
abbrev Four (n : ℕ) := Fin 4 → Raw (n+1)

def pick (u : Draw n) : Option (Row (n+1)) :=
  if n=0 then some (zeroWord _) else (select u).hit.map (fun i => coeffRow (u i.rev))

theorem pick_valid (u : Draw n) (v : Row (n+1)) (hit : pick u=some v) : Irreducible (divisor v) := by
  by_cases z : n=0
  · subst n
    simp [pick] at hit; subst v
    apply (GlobalParityModulusSelection.check_exact _).mp; rfl
  · rw [pick,if_neg z] at hit
    obtain ⟨i,found,eq⟩ := Option.map_eq_some_iff.mp hit
    exact eq ▸ selected found

theorem miss_prob (n : ℕ) :
    (Fintype.card {u : Draw n // pick u=none}:ℝ)/Fintype.card (Draw n) ≤ Real.exp (-4) := by
  classical
  cases n with
  | zero =>
    have none_ : IsEmpty {u : Draw 0 // pick u=none} := ⟨fun u => by simpa [pick] using u.property⟩
    simp [Fintype.card_eq_zero,Real.exp_pos,le_of_lt]
  | succ n =>
    have width : trials (n+1)=8*(n+1+1) := by simp [trials]
    let e : Draw (n+1) ≃ (Fin (8*(n+1+1))→Bits (n+1+1)) := Equiv.arrowCongr (finCongr width) (Equiv.refl _)
    have eq (u : Draw (n+1)) : pick u=none ↔ ∀ i, u i∉successful (n+1+1) := by
      simp only [pick,Nat.succ_ne_zero,if_false,Option.map_eq_none_iff]; exact rejected u
    let sub : {u : Draw (n+1) // pick u=none} ≃ misses (n+1+1) (8*(n+1+1)) :=
      Equiv.subtypeEquiv e (fun u => (eq u).trans ⟨fun h i => h _,fun h i => h ((finCongr width) i)⟩)
    rw [Fintype.card_congr sub,Fintype.card_congr e]
    exact all_miss_bound _ (by omega)

noncomputable def accepts {N : ℕ} (S : Finset (Fin N)) (u : Draw n) (r : Four n) : Prop :=
  match pick u with
  | none => False
  | some v => ¬∀ i, parity v S (r i)=0

theorem no_false_positive {N : ℕ} (u : Draw n) (r : Four n) : ¬accepts (∅ : Finset (Fin N)) u r := by
  unfold accepts
  cases pick u with
  | none => exact id
  | some v => simp [parity,GlobalParityCoordinates.count_]

noncomputable def chosen (n : ℕ) : Finset (Draw n) := univ.filter (fun u => (pick u).isSome)

theorem partition (n : ℕ) : Fintype.card {u : Draw n // pick u=none} + (chosen n).card = Fintype.card (Draw n) := by
  classical
  have eq : {u : Draw n // pick u=none} ≃ ((chosen n)ᶜ : Finset (Draw n)) :=
    Equiv.subtypeEquivRight (fun u => by simp [chosen])
  rw [Fintype.card_congr eq,Fintype.card_coe,add_comm]; exact card_add_card_compl _

noncomputable def yesCount {N : ℕ} (S : Finset (Fin N)) (u : Draw n) :=
  Fintype.card {r : Four n // accepts S u r}

theorem per_draw {N : ℕ} (S : Finset (Fin N)) (present : S.Nonempty) (size : 2*N≤2^(n+1))
    (u : Draw n) (hit : u∈chosen n) : 175*Fintype.card (Four n) ≤ 256*yesCount S u := by
  classical
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hit).2
  letI : Fact (Irreducible (divisor v)) := ⟨pick_valid u v found⟩
  let bad (r : Four n) := ∀ i, parity v S (r i)=0
  have h := raw_four v S present size
  have same : {r : Four n // accepts S u r} ≃ {r : Four n // ¬bad r} :=
    Equiv.subtypeEquivRight (fun _ => by simp [accepts,found,bad])
  have part : Fintype.card {r : Four n // bad r} + Fintype.card {r : Four n // ¬bad r} = Fintype.card (Four n) :=
    by rw [Fintype.card_subtype_compl bad]; have hl := Fintype.card_subtype_le bad; omega
  change 256*Fintype.card {r : Four n // bad r} < 81*Fintype.card (Four n) at h
  unfold yesCount; rw [Fintype.card_congr same]; omega

theorem count_joint {N : ℕ} (S : Finset (Fin N)) :
    Fintype.card {p : Draw n × Four n // accepts S p.1 p.2} = ∑ u : Draw n, yesCount S u := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (accepts S)),Fintype.card_sigma]; rfl

theorem joint_bound {N : ℕ} (S : Finset (Fin N)) (present : S.Nonempty) (size : 2*N≤2^(n+1)) :
    (1-Real.exp (-4))*(1-(3/4:ℝ)^4) ≤
      (Fintype.card {p : Draw n × Four n // accepts S p.1 p.2}:ℝ)/Fintype.card (Draw n × Four n) := by
  classical
  let A := Fintype.card (Draw n)
  let B := Fintype.card (Four n)
  let G := (chosen n).card
  let M := Fintype.card {u : Draw n // pick u=none}
  let Y := Fintype.card {p : Draw n × Four n // accepts S p.1 p.2}
  have hA : 0<(A:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<A)
  have hB : 0<(B:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<B)
  have eq : (M:ℝ)+G=A := by exact_mod_cast partition n
  have f : (M:ℝ)/A≤Real.exp (-4) := miss_prob n
  have g : (1-Real.exp (-4))*(A:ℝ)≤G := by have := (div_le_iff₀ hA).mp f; linarith
  have sum_ : G*(175*B) ≤ ∑ u∈chosen n, 256*yesCount S u := by
    simpa [G,B] using (sum_le_sum (fun u h => per_draw S present size u h) :
      (∑ _u∈chosen n, 175*B) ≤ _)
  have bound : G*(175*B) ≤ 256*Y := by
    apply sum_.trans
    rw [show Y=∑ u : Draw n, yesCount S u from count_joint S,Finset.mul_sum]
    exact sum_le_sum_of_subset (subset_univ _)
  have numeric : 1-(3/4:ℝ)^4=175/256 := by norm_num
  rw [numeric,Fintype.card_prod,Nat.cast_mul]
  change (1-Real.exp (-4))*(175/256:ℝ) ≤ (Y:ℝ)/((A:ℝ)*B)
  apply (le_div_iff₀ (mul_pos hA hB)).mpr
  have scaled := mul_le_mul_of_nonneg_right g (by positivity : 0≤175*(B:ℝ))
  have br : (G:ℝ)*(175*B)≤256*Y := by exact_mod_cast bound
  linarith only [scaled,br]

theorem greater_half : (1/2:ℝ)<(1-Real.exp (-4))*(1-(3/4:ℝ)^4) := by
  have := exp_four; norm_num at *; linarith

#print axioms joint_bound
#print axioms no_false_positive
end Paper7.GlobalParitySelectedFour
