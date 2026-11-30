import Paper7.NativeValueCommonLocal
import Paper7.NativeValueCommonValues

/-! One fixed outer relative accepting-path counter suffices for the
entire tagged source interface. The first-layer circuit count is fixed
before all tags, recursion depths, numerical coordinates and addresses. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf RingFiles
  CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound PermissionModulusLift.lifted
set_option maxHeartbeats 1500000

theorem all (O:Input→ℕ) (std:CountCompiler.IsCount O) (S:Addresses.Scope) (T:Addresses.SourceTables S):Upper O S.all:=by
  have packet:Upper O Addresses.packet:=first_level O _ _ (named_questions O std)
  have own:Upper O (Addresses.inherited S.entry):=first_level O _ _ (Archived.owner S.entry O std T.entries)
  have node:Upper O (Addresses.descendant S.node):=upper_one (contraction O std S.node T.nodes)
  have tuples:Upper O (Addresses.modes S.mode S.modeContext S.allowed):=upper_one (mode O std S.mode _ _ T.tupleTest T.modes)
  have leading:Upper O (Addresses.prefix_ S.mode S.stop):=upper_one (prefix_ O std S.mode S.stop T.modes)
  have partial_:Upper O (Addresses.leaves S.partialNode S.leafContext S.leafAllowed):=upper_one (leaf O std S.partialNode _ _ T.leaves T.leafTest)
  have cursor:Upper O S.leafPrefix:=upper_one (leaf O std S.partialNode _ _ T.leaves
    (LeafCursor.membership.reindex (LeafCursor.witness S.partialNode S.endAt S.fits)))
  have direct:Upper O (Addresses.probe S.probe):=upper_one (probe O std S.probe T.probes)
  exact join (root O std) (join packet (join own (join node (join (group O std S.group T.groups)
    (join tuples (join leading (join partial_ (join cursor (join direct
      (join (jet O std S.jet T.jets) (parent O std S.parent T.parent)))))))))))

theorem original (S:Addresses.Scope) (T:Addresses.SourceTables S):∃O:Input→ℕ,ReductionLanguages.SharpP O ∧ CountCompiler.IsCount O ∧
    OneRound (CountBits.oracle O) Addresses.packet.source Addresses.packet.value ∧
    OneRound (CountBits.oracle O) (Addresses.inherited S.entry).source (Addresses.inherited S.entry).value ∧
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Post (CountBits.oracle F) S.all.source S.all.value ∧
      Relative (CountBits.oracle F) S.all.source S.all.value:=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  obtain ⟨F,outer,op⟩:=realized std (all O std S T)
  exact ⟨O,sharp,std,named_questions O std,Archived.owner S.entry O std T.entries,F,outer,op,op.real F⟩

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.original
