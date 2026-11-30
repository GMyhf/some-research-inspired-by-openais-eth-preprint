import FixedUniformRate
import SharpFixedUniformDispatch
import SharpFixedCanonicalSize

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open CanonicalDispatch Concrete Incidence NativeIncidence
open scoped Classical

abbrev PosInput (k : ℕ) := {i : CanonicalDispatch.Input // 0 < i.n ∧ widthOK k i}

theorem inputLegal (i : CanonicalDispatch.Input) : CodeNormalization.legal i.n i.rows :=
  CodeNormalization.relation_legal i.n i.rows i.F i.exactRows

theorem inputCompat (i : CanonicalDispatch.Input) :
    CodeNormalization.hasDecodedRows i.n i.rows (inputLegal i) i.F := by
  have eq : i.F=CodeNormalization.decodeFormula i.n i.rows (inputLegal i) :=
    CodeNormalization.relation_decodes_formula i.n i.rows i.F i.exactRows
  intro C
  rw [eq,CodeNormalization.decodeFormula_mem]
  constructor
  · rintro ⟨row,mem,he⟩
    exact ⟨row,mem,fun l=>he ▸ CodeNormalization.decodeRow_mem i.n row (inputLegal i row mem) l⟩
  · rintro ⟨row,mem,h⟩
    exact ⟨row,mem,Finset.ext (fun l=>(CodeNormalization.decodeRow_mem i.n row (inputLegal i row mem) l).trans (h l).symm)⟩

theorem inputWidth {k : ℕ} (i : PosInput k) (C : i.val.F) : C.val.card≤k := by
  have eq : i.val.F=CodeNormalization.decodeFormula i.val.n i.val.rows (inputLegal i.val) :=
    CodeNormalization.relation_decodes_formula i.val.n i.val.rows i.val.F i.val.exactRows
  have mem : C.val ∈ CodeNormalization.decodeFormula i.val.n i.val.rows (inputLegal i.val) := eq ▸ C.property
  exact CodeNormalization.decode_width_uniform i.val.n k i.val.rows (inputLegal i.val) i.property.2 ⟨C.val,mem⟩

def positiveDescriptor (k : ℕ) (i : PosInput k)
    (cs : List i.val.F) (hd : cs.Nodup) (hc : ∀ C : i.val.F, C∈cs) : Raw.Input :=
  let q := input cs hd hc i.property.1
  let kind := emittedKind cs
  let s := NativeCallbackBank.nativeShape q kind (max k 3)
    (concrete_arity_guard cs hd hc i.property.1 k (inputWidth i))
  countingJob q (NativeCallbackBank.descriptor s i.val.n) kind

/-- Only the legal positive input's true emitted raw descriptor computation
remains explicit. The zero route, canonical interpretation, single machine
for every density, measured input size, exact output and visited resources
are already connected by this theorem. -/
theorem fixed_canonical_interface (k : ℕ)
    (cs : (i : PosInput k)→List i.val.F) (hd : ∀ i, (cs i).Nodup)
    (hc : ∀ i (C : i.val.F), C∈cs i)
    (producer : Computes (fun i : PosInput k => src i.val)
      (fun i => (positiveDescriptor k i (cs i) (hd i) (hc i)).source)) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B e K : ℕ,
      ∀ i : CanonicalDispatch.Input, widthOK k i → ∀ density : ℝ, 0 ≤ density →
        (0 < i.n → (i.F.card : ℝ) ≤ density*i.n) →
        let P := B*(size i)^e
        ∃ t : ℕ, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) t P := by
  obtain ⟨D,d,A,a,K,run⟩ := canonical_uniform_once_produced
    (fun i : PosInput k=>i.val.n) (fun i=>i.val.rows) (fun i=>i.val.F)
    cs hd hc (fun i=>i.property.1) k (fun i=>inputWidth i)
    (fun i=>inputLegal i.val) (fun i=>inputCompat i.val)
    (fun i=>i.property.2)
    (fun i=>CodeNormalization.complete_distinct_length_le_rows i.val.exactRows (cs i) (hd i) (hc i))
    producer
  have positive : PositiveSolver k D d A a K := by
    intro i hn hw density nonneg sparse
    exact run ⟨i,hn,hw⟩ density nonneg sparse
  obtain ⟨Z,o,B,e,go⟩ := uniform_count_dispatch k D d A a K positive
  exact ⟨Z,o,B,e,K,go⟩

#print axioms inputCompat
#print axioms inputWidth
#print axioms fixed_canonical_interface
end SharpETH.Fixed.ConcreteNative
