import TrackGenerator

/-! A local signed-subset scan never requests a row outside the one shared
bank. On each support it reads one native row, whose width and declared
maximum number of rows are separately controlled by the prepared bytes.
This is not the implementation of the whole local signed-subset scan. -/
noncomputable section
namespace SharpETH.Compact.LocalTrackedLookup
open Paper7 CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Paper7.MainDifferences NativeDfsControl NativeDfsControl.Files
open scoped BigOperators

variable {I U : Type} [DecidableEq U]

theorem count_le_terms (terms : List (Finset U)) (A : Finset U) :
    monomialCount terms A ≤ terms.length := by
  unfold monomialCount
  exact List.length_filter_le _ _

theorem count_le_framed_bytes (terms : List (Finset U)) (A : Finset U)
    (payload : Finset U → List Bool) :
    monomialCount terms A ≤ (TrackedTable.monoStream (terms.map payload)).length :=
  (count_le_terms terms A).trans (by
    simpa only [List.length_map] using TrackedTable.monoStream_count (terms.map payload))

/-- Bounded index in the per-input shared bank for every test and every
local Boolean support. It does not require that the candidate survive. -/
def index (terms : List (Finset U)) (A : Finset U) {Y : ℕ} (bound : terms.length≤Y) :
    Fin (Y+1) := ⟨monomialCount terms A,
      Nat.lt_succ_of_le ((count_le_terms terms A).trans bound)⟩

theorem exact_uniform :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : ℕ,
      ∀ (p d Y B : ℕ) (terms : List (Finset U)) (A : Finset U)
        (bound : terms.length≤Y), p≤B+1 → d≤B → Y≤B →
        let y := index terms A bound
        let src := (TrackedTable.archiveQuery p d Y y).file
        let answer := PermissionCoordinateInput.words p (d+1)
          (finiteReads p (d+1) (trackJet p d (monomialCount terms A : ℤ)))
        ∃ t ≤ C*(5*(B+1)^4+1)^e,
          FileCall.Returns D o (Fields.word src) (Fields.word answer) t t := by
  obtain ⟨D,o,C,e,run⟩ := TrackGenerator.uniform_lookup_machine
  refine ⟨D,o,C,e,?_⟩
  intro p d Y B terms A bound hp hd hY
  let y := index terms A bound
  obtain ⟨t,ht,hout⟩ := run p d Y y
  refine ⟨t,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (Nat.add_le_add_right (TrackedTable.archive_poly p d Y B y hp hd hY) 1) e)),?_⟩
  rw [TrackedTable.row_exact] at hout
  exact hout

#print axioms count_le_terms
#print axioms count_le_framed_bytes
#print axioms index
#print axioms exact_uniform
end SharpETH.Compact.LocalTrackedLookup