import Paper7.NativeValueProbeDirectOriginal
import Paper7.NativeValuePublicHermite

/-! The direct X,Y verifier supplies all actual ordinates at once.
The public polynomial programs write every Lagrange coefficient and
the entire original tapered Hermite recovery from those same words. -/
noncomputable section
namespace Paper7.NativeValueOracle.DirectInterpolation
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound Relative PermissionModulusLift.lifted
set_option maxHeartbeats 650000
variable {α:Type}
theorem lagrange (asked:α→PublicLagrange.At) (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (roots:ProbeDirect.Sources (PublicLagrange.query asked)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Relative (CountBits.oracle F) (PublicLagrange.file asked) (PublicLagrange.output asked):=by
  obtain ⟨F,member,op⟩:=ProbeDirect.original (PublicLagrange.query asked) O std roots
  exact ⟨F,member,(PublicLagrange.ordinates asked op).public_suffix F (copy (PublicLagrange.file asked)).second
    (Sampled.lagrange.reindex (fun a=>PublicLagrange.sampled (asked a))).computes⟩
theorem points (asked:α→PublicLagrange.At) (hyp:CountsInFP) (roots:ProbeDirect.Sources (PublicLagrange.query asked)):
    Prints (PublicLagrange.file asked) (fun a=>(PublicLagrange.sampled (asked a)).data):=by
  have all_:=ChoiceGrid.collect (PublicLagrange.file asked) (PublicLagrange.size_ asked)
    (fun a j=>ModeSample.word (PublicLagrange.query asked ⟨a,j⟩)) (PublicLagrange.count_.reindex asked)
    (ProbeDirect.ordinary (PublicLagrange.query asked) hyp roots)
  exact all_.congr (fun a=>PublicLagrange.spelling (asked a))
theorem lagrange_ordinary (asked:α→PublicLagrange.At) (hyp:CountsInFP) (roots:ProbeDirect.Sources (PublicLagrange.query asked)):
    Prints (PublicLagrange.file asked) (PublicLagrange.output asked):=
  ((copy (PublicLagrange.file asked)).second.both (points asked hyp roots)).then_
    (Sampled.lagrange.reindex (fun a=>PublicLagrange.sampled (asked a)))
variable (b:α→Level)
abbrev Sources:=ProbeDirect.Sources (PublicHermite.sample_ b)
theorem hermite (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Sources b):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Relative (CountBits.oracle F) (PublicHermite.raw b) (PublicHermite.output b):=by
  obtain ⟨F,member,op⟩:=ProbeDirect.original (PublicHermite.sample_ b) O std roots
  have fold_:=Post.many (PublicHermite.raw b) (PublicHermite.size_ b) (fun a j=>PublicHermite.retained b ⟨a,j⟩)
    (PublicSweep.high.reindex b) (PublicHermite.each b op)
  have rows:Post (CountBits.oracle F) (PublicHermite.raw b) (PublicHermite.table_ b):=fold_.congr (fun a=>PublicSweep.stream (b a))
  exact ⟨F,member,((PublicHermite.with_public rows (copy _).second).after (PublicHermite.decode b)).real F⟩
theorem hermite_ordinary (hyp:CountsInFP) (roots:Sources b):Prints (PublicHermite.raw b) (PublicHermite.output b):=by
  let asked:=PublicHermite.pts b;let s:=PublicLagrange.file asked
  have records:=((copy s).both (points asked hyp roots)).then_ (PublicHermite.local_file b)
  have each_:Prints (PublicHermite.item b) (PublicHermite.retained b):=
    MaskFile.choose (PublicSweep.flag.reindex (PublicHermite.ix b))
      ((PublicSweep.source.reindex (PublicHermite.ix b)).then_ records) (constant (PublicHermite.item b) [])
  have whole:=ChoiceGrid.collect (PublicHermite.raw b) (PublicHermite.size_ b) (fun a j=>PublicHermite.retained b ⟨a,j⟩)
    (PublicSweep.high.reindex b) each_
  have rows:Prints (PublicHermite.raw b) (PublicHermite.table_ b):=whole.congr (fun a=>PublicSweep.stream (b a))
  exact ((copy (PublicHermite.raw b)).second.both rows).then_ (Capped.totalize (PublicHermite.decode b))
end Paper7.NativeValueOracle.DirectInterpolation
#print axioms Paper7.NativeValueOracle.DirectInterpolation.lagrange
#print axioms Paper7.NativeValueOracle.DirectInterpolation.hermite
#print axioms Paper7.NativeValueOracle.DirectInterpolation.hermite_ordinary
