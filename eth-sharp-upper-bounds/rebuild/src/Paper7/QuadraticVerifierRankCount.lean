import Paper7.QuadraticVerifierRankReduction

/-! The computed independent system supplies its own mask count and
exact Walsh result. The affine coordinate lift gives an equivalence on
the actual sets of accepted ordinary assignments. -/

namespace Paper7.QuadraticVerifier.RankReduction
open scoped BigOperators

def zeroSet (rows : List (Poly n)) := zeros rows.get

theorem mem_zeroSet (rows : List (Poly n)) (x : X n) : x∈zeroSet rows ↔ Holds rows x := by
  simp only [zeroSet,zeros,Finset.mem_filter,Finset.mem_univ,true_and,Holds]
  constructor
  · intro h q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact h i
  · exact fun h i => h _ (List.get_mem _ _)

def Result.value {rows : List (Poly n)} : Result rows → ℤ
  | .inconsistent _ => 0
  | .reduced _ qs _ _ _ _ _ _ _ _ => count qs.get

def Result.masks {rows : List (Poly n)} : Result rows → ℕ
  | .inconsistent _ => 0
  | .reduced _ qs _ _ _ _ _ _ _ _ => 2^qs.length

def Result.innerCells {rows : List (Poly n)} : Result rows → ℕ
  | .inconsistent _ => 0
  | .reduced d qs _ _ _ _ _ _ _ _ => ∑ v : X qs.length,(solve d (weighted qs.get v)).cells

def solutionEquiv (rows : List (Poly n)) (final : List (Poly d))
    (up : X d →ᵃ[F] X n) (down : X n →ₗ[F] X d)
    (iff : ∀ y, Holds final y ↔ Holds rows (up y)) (left : ∀ y, down (up y)=y)
    (right : ∀ x, Holds rows x → up (down x)=x) :
    ↥(zeroSet final) ≃ ↥(zeroSet rows) where
  toFun y := ⟨up y.val,(mem_zeroSet ..).mpr ((iff y).mp ((mem_zeroSet ..).mp y.property))⟩
  invFun x := ⟨down x.val,(mem_zeroSet ..).mpr ((iff _).mpr (by
    have hx := (mem_zeroSet ..).mp x.property
    rw [right _ hx]
    exact hx))⟩
  left_inv y := Subtype.ext (left _)
  right_inv x := Subtype.ext (right _ ((mem_zeroSet ..).mp x.property))

theorem Result.correct {rows : List (Poly n)} (r : Result rows) : r.value=(zeroSet rows).card := by
  cases r with
  | inconsistent no =>
    have empty : zeroSet rows=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => no x ((mem_zeroSet ..).mp hx))
    simp [Result.value,empty]
  | reduced d qs up down _ _ _ iff left right =>
    have cnt := Fintype.card_congr (solutionEquiv rows qs up down iff left right)
    simp only [Fintype.card_coe] at cnt
    rw [Result.value,count_correct]
    exact_mod_cast cnt

theorem Result.mask_le {rows : List (Poly n)} (r : Result rows) : r.masks≤2^rows.length := by
  cases r with
  | inconsistent _ => exact Nat.zero_le _
  | reduced _ _ _ _ _ _ len _ _ _ => exact Nat.pow_le_pow_right (by decide) len

theorem Result.inner_bound {rows : List (Poly n)} (r : Result rows) :
    r.innerCells ≤ r.masks*(12*(n+1)^3) := by
  cases r with
  | inconsistent _ => simp [Result.innerCells,Result.masks]
  | reduced d qs _ _ _ dn _ _ _ _ =>
    exact (system_cells qs.get).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ dn) 3)))

theorem count_exact (n : ℕ) (rows : List (Poly n)) : (reduce n rows).value = (zeroSet rows).card :=
  (reduce n rows).correct

end Paper7.QuadraticVerifier.RankReduction

#print axioms Paper7.QuadraticVerifier.RankReduction.count_exact
#print axioms Paper7.QuadraticVerifier.RankReduction.Result.inner_bound
