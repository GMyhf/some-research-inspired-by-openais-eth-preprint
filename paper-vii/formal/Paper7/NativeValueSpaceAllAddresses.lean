import Paper7.NativeValueSpaceLanguage
import Paper7.NativeValueSpaceRoot

/-! All twelve original numerical address kinds at every legal depth
share a fixed ordinary polynomial-space machine. Its uniform
polynomial-time relativization asks only the single bounded-space
language on real machine/input/unary-space triples. -/
noncomputable section
namespace Paper7.NativeValueOracle.Addresses
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf
  CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages CountCompiler
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1400000

def Family.Space (D:Family):Prop:=SpaceFile.Runs D.source D.value
theorem Family.join_space (D E:Family):(D.join E).Space ↔ D.Space ∧ E.Space:=by
  constructor
  · intro h
    exact ⟨SpaceFile.then_ (SpaceFile.ordinary ((constant D.source [false]).both (copy D.source))) (SpaceFile.reindex h Sum.inl),
      SpaceFile.then_ (SpaceFile.ordinary ((constant E.source [true]).both (copy E.source))) (SpaceFile.reindex h Sum.inr)⟩
  · rintro ⟨l,r⟩;exact SpaceFile.joined _ _ _ _ l r

theorem space_all (S:Scope) (T:SourceTables S):S.all.Space:=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  have lower:=SpaceCount.raw_ordinary O sharp
  have relative {α:Type} {s v:α→Files.Word} (arg:∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      Relative (CountBits.oracle F) s v):SpaceFile.Runs s v:=by
    obtain ⟨F,member,code⟩:=arg;exact SpaceWindow.result_file _ _ _ code (SpaceCount.raw_relative F member lower)
  have one {α:Type} {s v:α→Files.Word} (arg:∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      OneRound (CountBits.oracle F) s v):SpaceFile.Runs s v:=by
    obtain ⟨F,member,code⟩:=arg;exact relative ⟨F,member,code.runs⟩
  have node:(descendant S.node).Space:=by
    obtain ⟨F,member,_,run_⟩:=Contraction.original_file S.node O std T.nodes
    exact relative ⟨F,member,run_⟩
  have leafPrefix:S.leafPrefix.Space:=one (LeafSubset.full S.partialNode _ _ O std T.leaves
    (LeafCursor.membership.reindex (LeafCursor.witness S.partialNode S.endAt S.fits)))
  unfold Scope.all;simp only [Family.join_space]
  exact ⟨SpaceCount.root,SpaceWindow.result_file _ _ _ (named_questions O std).runs lower,
    SpaceWindow.result_file _ _ _ (Archived.owner S.entry O std T.entries).runs lower,node,
    relative (GroupProduct.original S.group O std T.groups),
    one (ModePool.original S.mode _ _ T.tupleTest O std T.modes),one (ModeCut.original S.mode S.stop O std T.modes),
    one (LeafSubset.full S.partialNode _ _ O std T.leaves T.leafTest),leafPrefix,
    one (ProbeDirect.original S.probe O std T.probes),relative (DirectInterpolation.lagrange S.jet O std T.jets),
    relative (DirectInterpolation.hermite S.parent O std T.parent)⟩

theorem triple_all (S:Scope) (T:SourceTables S):Relative BoundedSpace.language S.all.source S.all.value:=
  SpaceFile.triple (space_all S T)

end Paper7.NativeValueOracle.Addresses
#print axioms Paper7.NativeValueOracle.Addresses.space_all
#print axioms Paper7.NativeValueOracle.Addresses.triple_all
