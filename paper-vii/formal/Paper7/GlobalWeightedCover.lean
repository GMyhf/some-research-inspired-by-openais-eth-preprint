import Paper7.GlobalWeightedBitBlocks

/-! A completely enumerated grouping of the original witness coordinates.
Each local tree reads at most t coordinates; incomplete last blocks use
constant false leaves. The original M coordinates are covered exactly
by the ordinary quotient/remainder indices.
-/
namespace Paper7.GlobalWeighted
open scoped Classical

def ceiling (M B : ℕ) : ℕ := (M+B-1)/B

theorem ceiling_covers (M B : ℕ) (hB : 0 < B) : M ≤ ceiling M B * B := by
  have h := Nat.mod_add_div (M+B-1) B
  have small := Nat.mod_lt (M+B-1) hB
  unfold ceiling
  rw [Nat.mul_comm B] at h
  omega

theorem ceiling_minimal (M B R : ℕ) (hB : 0 < B) (h : M ≤ R*B) : ceiling M B ≤ R := by
  unfold ceiling
  rw [Nat.div_le_iff_le_mul hB]
  omega

def slot (L t b a r : ℕ) : ℕ := b*(L*t)+a*t+r

def slotOption (M L t b : ℕ) (a : Fin L) (r : Fin t) : Option (Fin M) :=
  if h : slot L t b a.val r.val < M then some ⟨slot L t b a.val r.val, h⟩ else none

def group (M L t b : ℕ) (a : Fin L) : LocalTree (Fin M) :=
  LocalTree.options (List.ofFn (slotOption M L t b a))

theorem group_depth (M L t b : ℕ) (a : Fin L) : (group M L t b a).depth ≤ t := by
  exact (LocalTree.options_depth _).trans_eq List.length_ofFn

theorem group_value (M L t b : ℕ) (a : Fin L) (x : Fin M → Bool) :
    (group M L t b a).run x = true ↔
      ∃ r : Fin t, ∃ h : slot L t b a.val r.val < M,
        x ⟨slot L t b a.val r.val, h⟩ = true := by
  rw [group, LocalTree.options_run]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp hi
    by_cases h : slot L t b a.val r.val < M
    · have e : (⟨slot L t b a.val r.val, h⟩ : Fin M) = i := by
        simpa [slotOption, h] using hr
      exact ⟨r, h, by simpa only [e] using hx⟩
    · simp [slotOption, h] at hr
  · rintro ⟨r, h, hx⟩
    exact ⟨⟨_,h⟩, List.mem_ofFn.mpr ⟨r, by simp [slotOption, h]⟩, hx⟩

theorem coordinate_cover (M L t : ℕ) (hL : 0 < L) (ht : 0 < t) (i : Fin M) :
    ∃ b : Fin (ceiling M (L*t)), ∃ a : Fin L, ∃ r : Fin t,
      slot L t b.val a.val r.val = i.val := by
  have hB : 0 < L*t := Nat.mul_pos hL ht
  have hb : i.val/(L*t) < ceiling M (L*t) :=
    (Nat.div_lt_iff_lt_mul hB).mpr (i.isLt.trans_le (ceiling_covers M (L*t) hB))
  have ha : (i.val%(L*t))/t < L :=
    (Nat.div_lt_iff_lt_mul ht).mpr (Nat.mod_lt i.val hB)
  have hr : (i.val%(L*t))%t < t := Nat.mod_lt _ ht
  refine ⟨⟨_,hb⟩, ⟨_,ha⟩, ⟨_,hr⟩, ?_⟩
  have outer := Nat.div_add_mod i.val (L*t)
  have inner := Nat.div_add_mod (i.val%(L*t)) t
  change (i.val/(L*t))*(L*t)+((i.val%(L*t))/t)*t+(i.val%(L*t))%t=i.val
  rw [Nat.mul_comm (L*t)] at outer
  rw [Nat.mul_comm t] at inner
  omega

theorem groups_cover (M L t : ℕ) (hL : 0 < L) (ht : 0 < t) (x : Fin M → Bool) :
    (∃ b : Fin (ceiling M (L*t)), ∃ a : Fin L, (group M L t b.val a).run x = true) ↔
      ∃ i : Fin M, x i = true := by
  constructor
  · rintro ⟨b,a,h⟩
    obtain ⟨r,hr,hx⟩ := (group_value M L t b.val a x).mp h
    exact ⟨⟨_,hr⟩,hx⟩
  · rintro ⟨i,hi⟩
    obtain ⟨b,a,r,eq⟩ := coordinate_cover M L t hL ht i
    have valid : slot L t b.val a.val r.val < M := by simpa only [eq] using i.isLt
    refine ⟨b,a,(group_value M L t b.val a x).mpr ⟨r,valid,?_⟩⟩
    have e : (⟨slot L t b.val a.val r.val, valid⟩ : Fin M) = i := Fin.ext eq
    simpa [e] using hi

#print axioms groups_cover
end Paper7.GlobalWeighted
