import HighMaskWalk
import BranchAssignments
import SparseIncidence
import NativeLiveHigh
import NativeIncidenceQuery
import PortCode

namespace SharpETH.HighLaunch
open scoped BigOperators
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl.Files
set_option autoImplicit false
set_option warningAsError true

structure Query where
  n : ℕ
  H : Finset (Fin n)
  rows : List (List (Finset (Fin n)))

/-- H is the full original high-variable set, not the support of an individual row. -/
def Query.T (q : Query) (h : q.H → Bool) : Finset (Fin q.n) :=
  q.H.filter (fun i => if hi : i ∈ q.H then h ⟨i,hi⟩ else false)

def Query.F (q : Query) (h : q.H → Bool) : Finset (Fin q.n) := q.H \ q.T h

theorem branch_disjoint (q : Query) (h : q.H → Bool) : Disjoint (q.T h) (q.F h) := by
  rw [Finset.disjoint_left]
  intro i ht hf
  exact (Finset.mem_sdiff.mp hf).2 ht

theorem branch_high_eq (q : Query) (h : q.H → Bool) : q.T h ∪ q.F h = q.H :=
  Finset.union_sdiff_of_subset (Finset.filter_subset _ _)

def Query.job (q : Query) (h : q.H → Bool) (row : List (Finset (Fin q.n))) :
    NativeHighRow.Job := ⟨q.n,q.T h,q.F h,row⟩

abbrev Query.high (q : Query) (h : q.H → Bool) := LiveDomain.high (q.job h [])

abbrev Query.live (q : Query) (h : q.H → Bool) := LiveDomain.Free (q.high h)

def Query.row (q : Query) (h : q.H → Bool) (row : List (Finset (Fin q.n))) :
    List (Finset (q.live h)) :=
  (LiveDomain.normalized (q.job h row)).map (LiveDomain.project (q.high h))

def Query.liveRows (q : Query) (h : q.H → Bool) :
    List (List (Finset (q.live h))) :=
  (q.rows.map (q.row h)).filter (fun row=> !row.isEmpty)

private theorem all_clean {V : Type} (rows : List (List V)) (p : List V → Bool)
    (zero : p [] = true) : (rows.filter (fun row => !row.isEmpty)).all p = rows.all p := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row <;> simp [zero,ih]


/-- Original declared n is encoded separately; the live column count includes
even free positions absent from every residual row. -/
def Query.request (q : Query) (h : q.H → Bool) : List Bool :=
  pair (tally q.n)
    (pair (tally (Paper7.NativePhysicalSlots.slots (LiveDomain.free (q.high h))).length)
      (NativeIncidenceEnvelope.rowFrames (q.liveRows h)))

def liveIndicator (q : Query) (h : q.H → Bool) (a : Finset (q.live h)) : ℕ :=
  if q.liveRows h |>.all (fun r => decide (HighSubstitute.residue r a = 0))
  then 1 else 0

noncomputable def Query.liveCount (q : Query) (h : q.H → Bool) : ℕ :=
  ∑ a : Finset (q.live h), liveIndicator q h a

def sourceIndicator (q : Query) (a : Finset (Fin q.n)) : ℕ :=
  if q.rows.all (fun r => decide (HighSubstitute.residue r a = 0)) then 1 else 0

noncomputable def Query.sourceCount (q : Query) : ℕ :=
  ∑ a : Finset (Fin q.n), sourceIndicator q a

theorem live_indicator_eq (q : Query) (h : q.H → Bool) (a : Finset (q.live h)) :
    liveIndicator q h a = sourceIndicator q (a.map (LiveDomain.embed (q.high h)) ∪ q.T h) := by
  unfold liveIndicator sourceIndicator Query.liveRows
  rw [all_clean _ _ (by simp [HighSubstitute.residue]), List.all_map]
  have eq : (fun r : List (Finset (Fin q.n)) =>
      decide (HighSubstitute.residue (q.row h r) a = 0)) =
      (fun r => decide (HighSubstitute.residue r (a.map (LiveDomain.embed (q.high h)) ∪ q.T h) = 0)) := by
    funext row
    exact congrArg (fun z : ZMod 2 => decide (z=0))
      (LiveDomain.live_parity (q.job h row) a (branch_disjoint q h))
  simp only [Function.comp_def,eq]
  split <;> simp_all


theorem Query.source_count_bound (q : Query) : q.sourceCount ≤ 2^q.n := by
  classical
  calc
    _ ≤ ∑ _ : Finset (Fin q.n), (1:ℕ) := Finset.sum_le_sum (fun a _ => by
      unfold sourceIndicator
      split <;> omega)
    _ = _ := by simp

theorem high_branch_count_bound (q : Query) (deg : Fin q.n → ℕ) (A k : ℕ)
    (pos : 0 < A) (mean : (∑ i,deg i) ≤ A*q.n)
    (isHigh : q.H = Finset.univ.filter (fun i => A*k < deg i)) :
    q.H.card*k ≤ q.n := by
  rw [isHigh]
  exact high_incidence_count deg q.n A k pos mean

#print axioms live_indicator_eq
#print axioms Query.source_count_bound
#print axioms high_branch_count_bound
end SharpETH.HighLaunch
