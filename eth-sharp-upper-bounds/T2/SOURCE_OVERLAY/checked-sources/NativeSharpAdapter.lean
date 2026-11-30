import SourcePortOrder
import JetWordRoundtrip
import Paper7.NativeDfsPortWords
import Paper7.NativeDfsRootBaseRing
import Paper7.NativeDfsManuscript

/-!
# Staged CP74 binding: actual ports and ordinary reply

Until the frozen CP74 closure is rebuilt and this file passes in both
fresh roots, this source is a candidate adapter, not proof evidence.
The physical caller must still construct a single local decider and
discharge `a.job.valid` for the emitted descriptor on all root masks.
-/
noncomputable section
namespace SharpETH.Compact
open scoped BigOperators Polynomial
open Paper7 Polynomial
open NativeDfsActive NativeDfsActive.History NativeDfsActive.History.Raw
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem native_sourceBits {E B : ℕ} (endpoint : Fin E → Fin B) (v : Fin B)
    (σ : Fin E → Bool) :
    NativeDfsNetwork.PortWords.word endpoint v σ = sourceBits endpoint v σ := rfl

theorem native_decode_pair_agrees {E G H : ℕ} (N d : ℕ)
    (left : Fin E → Fin G) (right : Fin E → Fin H) (g : Fin G) (h : Fin H)
    (σ : Fin E → Bool) :
    decodePair N d (portIds left g) right h (NativeDfsNetwork.PortWords.word left g σ) =
      decodePair N d (portIds right h) left g (NativeDfsNetwork.PortWords.word right h σ) := by
  simp only [native_sourceBits]
  exact decode_pair_agrees N d left right g h σ

theorem native_reject_means_zero {R : Type} [Zero R] {E G H : ℕ} (N d : ℕ)
    (left : Fin E → Fin G) (right : Fin E → Fin H) (g : Fin G) (h : Fin H)
    (σ : Fin E → Bool)
    (layout : (pairIds left right g h).length = Nat.clog 2 (N.choose d))
    (invalid : N.choose d ≤ lowNum (pairBits left right g h σ))
    (f : ChoiceWord N d → R) :
    valueOrZero (decodePair N d (portIds left g) right h
      (NativeDfsNetwork.PortWords.word left g σ)) f = 0 ∧
    valueOrZero (decodePair N d (portIds right h) left g
      (NativeDfsNetwork.PortWords.word right h σ)) f = 0 := by
  simp only [native_sourceBits]
  exact reject_means_zero N d left right g h σ layout invalid f

def finiteReads (p ell : ℕ) (x : Jet p ell) (j : ℕ) : Coeff p :=
  if h : j < ell then readJet p ell ⟨j,h⟩ x else 0

theorem native_input_roundtrip (p ell : ℕ) (x : Jet p ell) :
    RootWord.input p ell (finiteReads p ell x) = x := by
  change takeJet p ell (∑ i : Fin ell,
    monomial i.val (finiteReads p ell x i.val)) = x
  simp only [finiteReads, dif_pos (Fin.isLt _)]
  exact read_all_jet_reconstruct p ell x

/-- The actual external NativeDfs output (base coordinates, not the
temporary extension coordinate bank) has our exact standard reads. -/
theorem native_reply_words (a : NativeDfsActive.Direct.Problem) :
    a.answer = PermissionCoordinateInput.words a.g.p a.g.ell
      (finiteReads a.g.p a.g.ell a.original) := by
  rw [a.original_answer]
  unfold PermissionCoordinateInput.words
  apply List.flatMap_congr
  intro j hj
  unfold finiteReads
  rw [dif_pos (List.mem_range.mp hj)]
  rfl

/-- The independent raw-bit parser uses exactly the native coefficient
file's little-endian bit order. -/
theorem lowBits_matches_native (w x : ℕ) :
    lowBits w x = List.ofFn (fun i : Fin w => x.testBit i) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [lowBits,List.ofFn_succ,ih]
    congr 1
    · simp [Nat.testBit_eq_decide_div_mod_eq]
    · apply congrArg List.ofFn
      funext i
      exact (Nat.testBit_succ x i).symm

theorem native_reply_bits (a : NativeDfsActive.Direct.Problem) :
    a.answer = (List.range a.g.ell).flatMap
      (fun j => lowBits a.g.p (finiteReads a.g.p a.g.ell a.original j).val) := by
  rw [native_reply_words]
  unfold PermissionCoordinateInput.words
  apply List.flatMap_congr
  intro j _
  rw [NativeBinary.encode, NativeBinary.low_digits, lowBits_matches_native]

/-- A same-run consequence of frozen CP74 D1, reusing its actual
ordinary file-call endpoint. This is conditional on a real local
coefficient evaluator; it is not an implementation of that evaluator. -/
theorem actual_base_file (D : Decider) (d : Fin D.k) (c : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K : ℕ,
    ∀ (a : NativeDfsActive.History.Raw.Input) (T W : ℕ),
      0 < a.g.ell → a.g.p ≤ c*(a.g.E+1) → a.job.valid D d T W →
      let P := A*(a.g.E+a.g.ell+declarationSize a.g+1)^e
      ∃ t : ℕ,
        (t : ℝ) ≤ (P : ℝ)*(T+1 : ℕ)*(2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.g.E (maximum a.g)) ∧
        FileCall.Returns Z o (Fields.word a.source)
          (Fields.word (PermissionCoordinateInput.words a.g.p a.g.ell
            (finiteReads a.g.p a.g.ell a.job.original))) t (P+4096*W) := by
  obtain ⟨Z,o,A,e,K,h⟩ := Paper7.NativeDfsActive.History.Raw.manuscript D d c
  refine ⟨Z,o,A,e,K,?_⟩
  intro a T W ell cap valid
  rw [← native_reply_words a.job]
  exact h a T W ell cap valid

/-- Exact local table as consumed by the physical D1 evaluator. -/
def localJob (g : OriginalGraph)
    (f : Fin (g.V+g.H) → List Bool → Jet g.p g.ell) : NativeDfsActive.Direct.Problem :=
  ⟨g, fun i bits => finiteReads g.p g.ell (f i bits)⟩

/-- Supplies the actual emitted query and expected reply bytes. A separate
single-machine implementation must still discharge the right-hand predicate. -/
theorem localJob_valid (g : OriginalGraph)
    (f : Fin (g.V+g.H) → List Bool → Jet g.p g.ell)
    (D : Decider) (o : Fin D.k) (T W : ℕ) :
    (localJob g f).valid D o T W ↔
    ∀ (σ : Fin g.E → Bool) (i : Fin (g.V+g.H)),
      let bits := (Query.mk (localJob g f).geom σ i).ports
      ∃ t ≤ T, FileCall.Returns D o
        (Fields.word (Files.pair g.descriptor
          (Files.pair (CircuitEncoding.Code.field g.width i.val) bits)))
        (Fields.word (PermissionCoordinateInput.words g.p g.ell
          (finiteReads g.p g.ell (f i bits)))) t W := Iff.rfl

theorem localJob_original (g : OriginalGraph)
    (f : Fin (g.V+g.H) → List Bool → Jet g.p g.ell) :
    (localJob g f).original = NativeNetwork.contraction
      (fromPorts g.x g.y (fun i => f (Fin.castAdd g.H i))
        (fun i => f (Fin.natAdd g.V i))) := by
  unfold NativeDfsActive.Direct.Problem.original
  have hentry (i : Fin (g.V+g.H)) (bits : List Bool) :
      (localJob g f).originalEntry i bits = f i bits :=
    native_input_roundtrip g.p g.ell (f i bits)
  change NativeNetwork.contraction (fromPorts g.x g.y (fun i => (localJob g f).originalEntry (Fin.castAdd g.H i)) (fun i => (localJob g f).originalEntry (Fin.natAdd g.V i))) = _
  have left : (fun i : Fin g.V => (localJob g f).originalEntry (Fin.castAdd g.H i)) =
      fun i => f (Fin.castAdd g.H i) := by
    funext i bits
    exact hentry _ _
  have right : (fun i : Fin g.H => (localJob g f).originalEntry (Fin.natAdd g.V i)) =
      fun i => f (Fin.natAdd g.V i) := by
    funext i bits
    exact hentry _ _
  rw [left,right]

theorem localJob_mask_sum (g : OriginalGraph)
    (f : Fin (g.V+g.H) → List Bool → Jet g.p g.ell) :
    (localJob g f).original =
      ∑ h ∈ Finset.range (2^g.E),
        ∏ i, rowEntry g.x g.y (fun j => f (Fin.castAdd g.H j))
          (fun j => f (Fin.natAdd g.V j)) (CircuitBlocks.Boundary.BlockEntry.digits g.E h) i := by
  rw [localJob_original, NativeDfsLeaf.all_masks]

#print axioms localJob_valid
#print axioms localJob_original
#print axioms localJob_mask_sum

#print axioms native_sourceBits
#print axioms native_decode_pair_agrees
#print axioms native_reject_means_zero
#print axioms finiteReads
#print axioms native_input_roundtrip
#print axioms native_reply_words
#print axioms lowBits_matches_native
#print axioms native_reply_bits
#print axioms actual_base_file
end SharpETH.Compact

