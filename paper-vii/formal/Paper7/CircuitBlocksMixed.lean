import Paper7.CircuitBlocksAffineSplit

/-! A different quadratic cut is permitted at every affine leaf and
every supplied port assignment. The real counts are added on the
disjoint affine halves and all outgoing pins remain in every leaf. -/

namespace Paper7.CircuitBlocks.Local
open QuadraticVerifier QuadraticVerifier.RankReduction QuadraticVerifier.SelectedIndex

inductive Tree (n : ℕ) : ℕ→Type where
  | leaf {k : ℕ} (cut : Fin n→Bool) : Tree n k
  | branch {k : ℕ} (test : Affine (k+1)) (pivot : Fin (k+1)) (hit : test.l pivot=1)
      (low high : Tree n k) : Tree n (k+1)

def Valid (B : Block w p n d) (a : Fin p→Bool) : {k : ℕ} → Tree n k → (X k→ᵃ[F] X w) → Prop
  | _,.leaf c,chart => Quadratic B a chart c
  | _,.branch h j _ lo hi,chart =>
    Valid B a lo (chart.comp (branchMap h j false)) ∧ Valid B a hi (chart.comp (branchMap h j true))

structure Report where
  result : ℤ
  masks : ℕ
  cells : ℕ
  leaves : ℕ
  branches : ℕ

def run (B : Block w p n d) (a : Fin p→Bool) : {k : ℕ} → Tree n k → (X k→ᵃ[F] X w) → Report
  | _,.leaf c,chart =>
    let r := leaf B a chart c
    ⟨r.streamValue,r.masks,r.innerCells,1,0⟩
  | _,.branch h j _ lo hi,chart =>
    let l := run B a lo (chart.comp (branchMap h j false))
    let r := run B a hi (chart.comp (branchMap h j true))
    ⟨l.result+r.result,l.masks+r.masks,l.cells+r.cells,l.leaves+r.leaves,l.branches+r.branches+1⟩

theorem run_exact (B : Block w p n d) (a : Fin p→Bool) (t : Tree n k) (chart : X k→ᵃ[F] X w)
    (valid : Valid B a t chart) :
    (run B a t chart).result=(mass (fun x => Accept B a (chart x)):ℤ) := by
  induction t with
  | leaf cut => exact (leaf_exact B a chart cut valid).1
  | branch h j hit lo hi ih jh =>
    rw [run]
    change (run B a lo _).result+(run B a hi _).result=_
    rw [ih _ valid.1,jh _ valid.2,branch_mass h j hit,Nat.cast_add]
    rfl

def depth : {k : ℕ} → Tree n k → ℕ
  | _,.leaf _ => 0
  | _,.branch _ _ _ l r => max (depth l) (depth r)+1

def Small (t : ℕ) : {k : ℕ} → Tree n k → Prop
  | _,.leaf c => count c≤t
  | _,.branch _ _ _ l r => Small t l ∧ Small t r

theorem run_shape (B : Block w p n d) (a : Fin p→Bool) (t : Tree n k) (chart : X k→ᵃ[F] X w) :
    (run B a t chart).leaves≤2^depth t ∧ (run B a t chart).leaves=(run B a t chart).branches+1 := by
  induction t with
  | leaf c => exact ⟨le_rfl,rfl⟩
  | branch h j hit l r ih jh =>
    obtain ⟨ll,le⟩ := ih (chart.comp (branchMap h j false))
    obtain ⟨rl,re⟩ := jh (chart.comp (branchMap h j true))
    have x := ll.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (depth l) (depth r)))
    have y := rl.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (depth l) (depth r)))
    simp only [run,depth,pow_succ]
    exact ⟨by omega,by omega⟩

theorem run_masks (B : Block w p n d) (a : Fin p→Bool) (t : Tree n k) (chart : X k→ᵃ[F] X w)
    (budget : ℕ) (small : Small budget t) :
    (run B a t chart).masks≤(run B a t chart).leaves*2^(budget+d) := by
  induction t with
  | leaf cut =>
    have bound := (leaf B a chart cut).mask_le
    simp only [leaf,rows,List.length_ofFn] at bound
    exact (bound.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right small d))).trans_eq (Nat.one_mul _).symm
  | branch h j hit lo hi ih jh =>
    have l := ih (chart.comp (branchMap h j false)) small.1
    have r := jh (chart.comp (branchMap h j true)) small.2
    simpa only [run,Nat.add_mul] using Nat.add_le_add l r

theorem cost_cap (B : Block w p n d) (a : Fin p→Bool) (t : Tree n k) (chart : X k→ᵃ[F] X w)
    (budget : ℕ) (small : Small budget t) : (run B a t chart).masks≤2^(depth t+budget+d) := by
  rw [Nat.add_assoc,pow_add]
  exact (run_masks B a t chart budget small).trans (Nat.mul_le_mul_right _ (run_shape B a t chart).1)

def mixed (B : Block w p n d) (a : Fin p→Bool) (t : Tree n w) :=
  run B a t (AffineMap.id F (X w))

theorem original_entry (B : Block w p n d) (a : Fin p→Bool) (t : Tree n w)
    (valid : Valid B a t (AffineMap.id F (X w))) :
    (mixed B a t).result=(Nat.card {x : X w // Accept B a x}:ℤ) :=
  run_exact B a t _ valid

end Paper7.CircuitBlocks.Local
#print axioms Paper7.CircuitBlocks.Local.original_entry
#print axioms Paper7.CircuitBlocks.Local.cost_cap
