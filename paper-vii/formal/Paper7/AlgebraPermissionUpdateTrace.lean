import Paper7.AlgebraPermissionProtocolLeaves
import Paper7.AlgebraPermissionMixedPrice

/-! The actual time-indexed rational update contributions, padded by zero
after halting, and numerical functions computed by a variable binary
interaction across an original physical cut. -/

namespace Paper7.PermissionUpdateTrace

open Finset CopyCuts PermissionJointPrice PermissionMixedBlocks PermissionProtocolLeaves FourierProtocol
open scoped BigOperators Classical

variable {N K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

def position (l : List (Q×ℚ)) (i : ℕ) (q : Q) : ℚ :=
  match l[i]? with
  | none => 0
  | some a => if q=a.1 then a.2 else 0

theorem sum_positions (l : List (Q×ℚ)) (T : ℕ) (bound : l.length ≤ T) :
    (∑ i : Fin T, ∑ q, position l i.val q) = (l.map Prod.snd).sum := by
  induction l generalizing T with
  | nil => simp [position]
  | cons h tail ih =>
    cases T with
    | zero => simp at bound
    | succ T =>
      have fit : tail.length ≤ T := by simpa using bound
      rw [Fin.sum_univ_succ]
      change (∑ q, (if q=h.1 then h.2 else 0)) + (∑ i : Fin T, ∑ q, position tail i.val q) = _
      simp [ih T fit]

structure Local (C : Q → Port N K → Bool) (q : Q) where
  width : ℕ
  tree : Tree (Side C q true) (Side C q false)
  lhs : Leaf tree → Fin width → Side C q true → ℚ
  rhs : Leaf tree → Fin width → Side C q false → ℚ

variable {C : Q → Port N K → Bool} {q : Q} (a : Local C q)

noncomputable def scalar : Products C where
  cut := q
  count := Fintype.card (Leaf a.tree × Fin a.width)
  coeff _ := 1
  left i := let j := (Fintype.equivFin (Leaf a.tree × Fin a.width)).symm i
            row a.tree a.lhs j.1 j.2
  right i := let j := (Fintype.equivFin (Leaf a.tree × Fin a.width)).symm i
             col a.tree a.rhs j.1 j.2

noncomputable def item : Item C := .products (scalar a)

omit [Fintype Q] [DecidableEq Q] in
theorem cost : (item a).capacity ≤ 2^a.tree.depth*a.width := by
  change Fintype.card (Leaf a.tree × Fin a.width) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (leaf_count a.tree)

omit [Fintype Q] [DecidableEq Q] in
theorem evaluates (x : Port N K → Bool) :
    (item a).raw x = eval a.tree a.lhs a.rhs (fun p => x p.val) (fun p => x p.val) := by
  let l : Side C q true := fun p=>x p.val
  let r : Side C q false := fun p=>x p.val
  let f (i : Leaf a.tree × Fin a.width) := row a.tree a.lhs i.1 i.2 l * col a.tree a.rhs i.1 i.2 r
  let e := Fintype.equivFin (Leaf a.tree × Fin a.width)
  have H : (item a).raw x = ∑ i, f (e.symm i) := by simp [Item.raw,item,Item.Index,Item.terms,scalar,work,e,f,l,r]
  rw [H,Equiv.sum_comp]
  rw [Fintype.sum_prod_type]
  exact expansion a.tree a.lhs a.rhs l r

variable (run : (Port N K→Bool) → List (Q×ℚ))

noncomputable def longest := univ.sup (fun x => (run x).length)

omit [Fintype Q] [DecidableEq Q] in
theorem bound (x : Port N K→Bool) : (run x).length ≤ longest run :=
  le_sup (f:=fun z=>(run z).length) (mem_univ x)

omit [Fintype Q] [DecidableEq Q] in
theorem witness (time : (Port N K→Bool)→ℕ) (charge : ∀ x, (run x).length ≤ time x) :
    ∃ x, (run x).length = longest run ∧ longest run ≤ time x := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup (univ : Finset (Port N K→Bool)) univ_nonempty (fun z => (run z).length)
  exact ⟨x,h.symm,h.le.trans (charge x)⟩

variable (P : (i : Fin (longest run)) → (q : Q) → Local C q)

theorem assembled (faithful : ∀ i q x, eval (P i q).tree (P i q).lhs (P i q).rhs
       (fun p => x p.val) (fun p => x p.val) = position (run x) i.val q) (x : Port N K→Bool) :
    (∑ iq : Fin (longest run) × Q, (item (P iq.1 iq.2)).raw x) = ((run x).map Prod.snd).sum := by
  rw [Fintype.sum_prod_type]
  simp only [evaluates,faithful]
  exact sum_positions _ _ (bound run x)

#print axioms sum_positions
#print axioms cost
#print axioms evaluates
#print axioms assembled
#print axioms witness

end Paper7.PermissionUpdateTrace
