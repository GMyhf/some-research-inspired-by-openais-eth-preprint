import Paper7.AlgebraPermissionBudget
import Paper7.FinitePrecisionActiveWidths

/-! Each literal is obtained from the single quotient word in blocks. A
literal uses the flags of one short residue block, not a table over the
full permission cube. The existing width trimming theorem is applied
before transporting the program to the actual packed input. -/

namespace Paper7.PermissionDigits

open FinitePrecision PermissionBudget
open scoped BigOperators Classical

variable {I : Type} {side : I → ℕ} {caps : List ℕ}

private theorem ready_sum {J : Type} [Fintype J] (values : J → Box side → ℤ)
    (available : ∀ j, Ready side caps (values j)) :
    Ready side caps (fun x => ∑ j, values j x) := by
  intro w
  have sum (s : Finset J) :
      Staged side caps w (fun x => ((∑ j ∈ s, values j x : ℤ) : Word w)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Staged.constant (side := side) caps w 0
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj, Int.cast_add] using (available j w).add ih
  exact sum Finset.univ

theorem block_literal {s j : ℕ} (hj : j < s) (f : Box side → ℕ)
    (hf : Ready side caps (fun x => (f x : ℤ))) :
    Ready side (blockPrice s :: caps) (fun x => (((f x).testBit j).toNat : ℤ)) := by
  let term (r : Fin (2 ^ s)) (x : Box side) : ℤ :=
    if (f x : ℤ) ≡ (r.val : ℤ) [ZMOD (2 : ℤ) ^ s] then (r.val.testBit j).toNat else 0
  have available (r : Fin (2 ^ s)) : Ready side (blockPrice s :: caps) (term r) := by
    have flag := stage_class_flag (s := s) (a := blockPrice s) le_rfl hf (r.val : ℤ)
    intro w
    have v := (flag w).mul (Staged.constant _ w ((r.val.testBit j).toNat : ℤ))
    convert v using 1
    funext x
    dsimp only [term]
    split_ifs <;> simp
  have same (x : Box side) (r : Fin (2 ^ s)) :
      (f x : ℤ) ≡ (r.val : ℤ) [ZMOD (2 : ℤ) ^ s] ↔ f x % 2 ^ s = r.val := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, Int.natCast_modEq_iff]
    change f x % 2 ^ s = r.val % 2 ^ s ↔ _
    rw [Nat.mod_eq_of_lt r.isLt]
  have exact (x : Box side) : (∑ r, term r x) = ((f x).testBit j).toNat := by
    let r : Fin (2 ^ s) := ⟨f x % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    rw [Finset.sum_eq_single r]
    · simp [term, same, r, Nat.testBit_mod_two_pow, hj]
    · intro z _ hz
      have ne : f x % 2 ^ s ≠ z.val := fun h => hz (Fin.ext h.symm)
      simp [term, same, ne]
    · simp
  exact fun w => (funext fun x => congrArg (fun z : ℤ => (z : Word w)) (exact x)) ▸
    (ready_sum term available w)

def capsFor (n u : ℕ) := List.replicate n (blockPrice u)

theorem caps_depth (n u : ℕ) : depthOfSchedule (capsFor n u) = n * u := by
  rw [capsFor, depth_replicate, blockPrice, Nat.sub_add_cancel (Nat.two_pow_pos _),
    Nat.log_pow (by decide : 1 < 2)]

theorem blocks_cover (w u : ℕ) (hu : 0 < u) : w ≤ blocks w u * u := by
  have hr := Nat.mod_lt (w + u - 1) hu
  have h := Nat.mod_add_div (w + u - 1) u
  rw [blocks, Nat.mul_comm ((w + u - 1) / u) u]
  omega

theorem carry (a n : ℕ) {w f} (h : Staged side caps w f) :
    Staged side (List.replicate n a ++ caps) w f := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using ih.carry a

theorem all_literals {w u n : ℕ} (hu : 0 < u) (i : Fin w) (out : ℕ) :
    Staged (fun _ : Unit => n) (capsFor (blocks w u) u) out
      (fun x => (((x ()).val.testBit i.val).toNat : Word out)) := by
  let d := i.val / u
  let j := i.val % u
  have small : d + 1 ≤ blocks w u := by
    have h := blocks_cover w u hu
    apply Nat.succ_le_of_lt
    exact (Nat.div_lt_iff_lt_mul hu).mpr (i.isLt.trans_le h)
  let quotient (x : Box (fun _ : Unit => n)) := (x ()).val / 2 ^ (d * u)
  have state : Ready (fun _ : Unit => n) (capsFor d u) (fun x => (quotient x : ℤ)) := by
    simpa only [caps_depth, quotient, Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat] using
      (schedule_coordinates (side := fun _ : Unit => n) (capsFor d u) ()).1
  have extracted := block_literal (s := u) (j := j) (Nat.mod_lt _ hu) quotient state out
  have address : j + d * u = i.val := by
    simpa only [j, d, Nat.mul_comm] using Nat.mod_add_div i.val u
  have digit (x : Box (fun _ : Unit => n)) : (quotient x).testBit j = (x ()).val.testBit i.val := by
    dsimp only [quotient]
    rw [Nat.testBit_div_two_pow]
    congr 1
  have all := carry (blockPrice u) (blocks w u - (d + 1)) extracted
  have schedule : List.replicate (blocks w u - (d + 1)) (blockPrice u) ++
      (blockPrice u :: capsFor d u) = capsFor (blocks w u) u := by
    rw [capsFor, ← List.replicate_succ, ← List.replicate_add, Nat.sub_add_cancel small]
    rfl
  simpa only [schedule, digit, Int.cast_natCast] using all

#print axioms block_literal
#print axioms caps_depth
#print axioms blocks_cover
#print axioms all_literals

end Paper7.PermissionDigits
