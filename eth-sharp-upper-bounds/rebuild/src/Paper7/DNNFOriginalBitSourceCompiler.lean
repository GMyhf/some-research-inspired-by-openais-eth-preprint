import Paper7.DNNFOriginalBitCompiler
import Paper7.DNNFOriginalRun

/-! A complete executable byte-free source/target adapter. The charged
suffix is exactly the physical generator from prepared nice-record bits
onwards. The equality handles malformed input and trailing material too. -/
namespace Paper7.DNNF.OrdinarySource.BitCompiler
open DefinitionalCNF OrdinaryFile OrdinaryFile.Writer OrdinaryTree BitStream
variable {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ}

def fromParsed (e : V ≃ Fin m) (f : W ≃ Fin n) (prune : Bool) (s : Shape (V ⊕ W)) (F : CNF (V ⊕ W)) :=
  let t := s.asTree.forFormula F
  let w := widthOf t
  let names := joined e f
  let B := (t.finish names).tree
  let T := B.orderedRecords names
  let bound := B.ordered_bounded names w (finish_width names t w ((widthOf_le t w).mpr le_rfl))
  let result := compileBits (m := m) (n := n) prune (nicePins names T bound)
  (result.1, (compiler m n B.size w prune).gates + result.2)

theorem fromParsed_exact (e : V ≃ Fin m) (f : W ≃ Fin n) (prune : Bool) (s : Shape (V ⊕ W))
    (F : CNF (V ⊕ W)) :
    (fromParsed e f prune s F).1 = (file ((address m).via e)).bits
      ⟨(generate (joined e f) s F).1,selected prune (generate (joined e f) s F).2⟩ := by
  simp only [fromParsed,compileBits_exact,generate,materialize_eq]

theorem fromParsed_work (e : V ≃ Fin m) (f : W ≃ Fin n) (prune : Bool) (s : Shape (V ⊕ W))
    (F : CNF (V ⊕ W)) :
    let t := s.asTree.forFormula F
    let w := widthOf t
    let N := (t.finish (joined e f)).tree.size
    let g := N*2^w*5
    (fromParsed e f prune s F).2 ≤ nicePrice (addressWidth (m+n)) N w +
      ((if prune then markPrice g else 1)+g*rowPrice m n g+3*g+3*bitsBound g (addressWidth m)) :=
  compileBits_cost e f _ _ prune

def runWithSuffixWork (e : V ≃ Fin m) (f : W ≃ Fin n) (prune : Bool) (tape : Tape) :
    Option (Tape × ℕ) := do
  let ((s,F),tail) ← (sourceCodec ((address (m+n)).via (joined e f))).parse tape
  if !tail.isEmpty then return ← none
  return fromParsed e f prune s F

theorem source_tape_exact (e : V ≃ Fin m) (f : W ≃ Fin n) (prune : Bool) (tape : Tape) :
    (runWithSuffixWork e f prune tape).map Prod.fst = OrdinarySource.run (joined e f) e prune tape := by
  cases input : (sourceCodec ((address (m+n)).via (joined e f))).parse tape with
  | none => simp [runWithSuffixWork,OrdinarySource.run,input]
  | some x =>
    obtain ⟨⟨s,F⟩,tail⟩ := x
    cases tail <;> simp [runWithSuffixWork,OrdinarySource.run,input,fromParsed_exact,selected]

end Paper7.DNNF.OrdinarySource.BitCompiler
#print axioms Paper7.DNNF.OrdinarySource.BitCompiler.fromParsed_work
#print axioms Paper7.DNNF.OrdinarySource.BitCompiler.source_tape_exact
