import Paper7.QuadraticVerifierSelectedIndex
import Paper7.QuadraticVerifierSelectedInterpolation
import Paper7.QuadraticVerifierRankStream

/-! C2 on a particular shared DAG, with exactly its selected gates.
The executable pipeline samples the actual cut equations, constructs
dense coefficient rows, eliminates dependencies and streams masks. -/

namespace Paper7.QuadraticVerifier.SelectedCount
open SharedCircuit TruthCNF SelectedIndex SelectedInterpolation RankReduction
variable {n w : ℕ} (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)

def Quadratic := ∀ j,∃ q : Poly (w+SelectedIndex.count c),
  ∀ y,SelectedIndex.equation p o c j y=q.eval y

def rows : List (Poly (w+SelectedIndex.count c)) :=
  List.ofFn fun j=>sample (SelectedIndex.equation p o c j)

theorem row_eval (h : Quadratic p o c) (j : Fin (SelectedIndex.count c+1))
    (y : X (w+SelectedIndex.count c)) :
    (sample (SelectedIndex.equation p o c j)).eval y=SelectedIndex.equation p o c j y :=
  reconstruct _ (h j) y

theorem rows_iff (h : Quadratic p o c) (y : X (w+SelectedIndex.count c)) :
    Holds (rows p o c) y ↔ ∀ j,SelectedIndex.equation p o c j y=0 := by
  constructor
  · intro all j
    rw [←row_eval p o c h]
    exact all _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro all q mem
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    exact (row_eval p o c h j y).trans (all j)

theorem raw_zero (y : X (w+SelectedIndex.count c)) :
    (∀ j,SelectedIndex.equation p o c j y=0) ↔
      ∀ j,Selected.equation p o c ((assignment c).symm y).1
        ((assignment c).symm y).2 j=0 := by
  simpa only [Equiv.apply_symm_apply] using all_zero p o c ((assignment c).symm y)

def solutionEquiv (h : Quadratic p o c) :
    ↥(zeroSet (rows p o c)) ≃ Selected.solutions p o c where
  toFun y:=⟨(assignment c).symm y.val,(raw_zero p o c y).mp
    ((rows_iff p o c h y).mp ((mem_zeroSet ..).mp y.property))⟩
  invFun v:=⟨assignment c v.val,(mem_zeroSet ..).mpr
    ((rows_iff p o c h _).mpr ((all_zero p o c v.val).mpr v.property))⟩
  left_inv y:=Subtype.ext ((assignment c).apply_symm_apply y.val)
  right_inv v:=Subtype.ext ((assignment c).symm_apply_apply v.val)

def run := (reduce (w+SelectedIndex.count c) (rows p o c)).streamValue

/-- No polynomial witness or uniqueness proof is an input to `run`.
The degree promise justifies its interpolation of the original functions. -/
theorem exact (h : Quadratic p o c) : run p o c=
    (Nat.card {x : Fin w→Bool // p.run (Gate.value x) o=true}:ℤ) := by
  rw [run,stream_correct]
  have card:=Nat.card_congr ((solutionEquiv p o c h).trans (Selected.solutionEquiv p o c))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at card
  exact congrArg (fun a : ℕ=>(a:ℤ)) card

theorem row_count : (rows p o c).length=SelectedIndex.count c+1 := by simp [rows]

theorem mask_bound : (reduce (w+SelectedIndex.count c) (rows p o c)).masks≤
    2^(SelectedIndex.count c+1) := by
  simpa only [row_count] using (reduce (w+SelectedIndex.count c) (rows p o c)).mask_le

theorem inner_work : (reduce (w+SelectedIndex.count c) (rows p o c)).innerCells≤
    (reduce (w+SelectedIndex.count c) (rows p o c)).masks *
      (12*(w+SelectedIndex.count c+1)^3) :=
  (reduce (w+SelectedIndex.count c) (rows p o c)).inner_bound

#print axioms exact
#print axioms mask_bound
#print axioms inner_work
end Paper7.QuadraticVerifier.SelectedCount
