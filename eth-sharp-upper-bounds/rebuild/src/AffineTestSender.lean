import CanonicalRagged
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsLeafMaskFile
import Paper7.NativeDfsFileCallback

/-! Input flags and masks are all physical framed words. No truth table or
polynomial is evaluated by this sender. -/
namespace SharpETH.GeneralSender
open Paper7 NativeDfsControl Files
open Paper7.ReductionLanguages (Decider)
open Paper7.CircuitLanguages
open NativeDfsLeaf.MaskFile (choose)

abbrev W := List Bool

structure Stage where
  n : Nat
  rhs : Bool
  records : W

def Stage.input (s : Stage) : W := pair (tally s.n) (pair [s.rhs] s.records)
def Stage.zeroMask (s : Stage) : W := List.replicate s.n false

def Stage.out (s : Stage) : W :=
  if s.rhs then pair s.zeroMask s.records else s.records

/-- The optional affine constant is emitted as the all-false width-n
monomial mask. It is not encoded as a zero-length record when n>0. -/
theorem prints_affine_row : Prints Stage.input Stage.out := by
  let src := Stage.input
  have all := copy src
  have n := all.first
  have rhs := all.second.first
  have srcRows := all.second.second
  have zeros : Prints src Stage.zeroMask := by
    apply (n.then_ (substitute (fun s : Stage=>tally s.n) (fun _=>[false]))).congr
    intro s
    change (List.replicate s.n true).flatMap (fun _=>[false])=List.replicate s.n false
    simp [←List.map_eq_flatMap]
  apply (choose rhs (zeros.both srcRows) srcRows).congr
  intro s
  cases h:s.rhs <;> simp [Stage.out,h]

theorem returns_affine_row :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ s : Stage,
      ∃ t ≤ C*(s.input.length+1)^e,
        FileCall.Returns D o (Fields.word s.input) (Fields.word s.out) t
          (C*(s.input.length+1)^e) := by
  obtain ⟨D,o,C,e,h⟩ := prints_affine_row.returns
  refine ⟨D,o,C,e,?_⟩
  intro s
  obtain ⟨t,ht,run_⟩ := h s
  exact ⟨t,ht,space_mono run_ ht⟩

theorem affine_word_length (s : Stage) :
    s.out.length ≤ s.records.length+2*s.n+1 := by
  by_cases h:s.rhs
  · simp only [Stage.out,h,if_true]
    change (SharpUpper.Canonical.pair s.zeroMask s.records).length ≤ _
    rw [SharpUpper.Canonical.pair_length]
    simp only [Stage.zeroMask,List.length_replicate]
    omega
  · simp [Stage.out,h]
    omega

/-- Singleton outer list frame around the ordered monomial records. -/
def Stage.query (s : Stage) : W := pair (tally s.n) (pair s.out [])

theorem prints_query : Prints Stage.input Stage.query := by
  have n : Prints Stage.input (fun s=>tally s.n) := (copy Stage.input).first
  exact n.both (prints_affine_row.both (constant Stage.input []))

theorem returns_query :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ s : Stage,
      ∃ t ≤ C*(s.input.length+1)^e,
        FileCall.Returns D o (Fields.word s.input) (Fields.word s.query) t
          (C*(s.input.length+1)^e) := by
  obtain ⟨D,o,C,e,h⟩ := prints_query.returns
  refine ⟨D,o,C,e,?_⟩
  intro s
  obtain ⟨t,ht,run_⟩ := h s
  exact ⟨t,ht,space_mono run_ ht⟩

#print axioms prints_affine_row
#print axioms returns_affine_row
#print axioms affine_word_length
#print axioms prints_query
#print axioms returns_query
end SharpETH.GeneralSender
