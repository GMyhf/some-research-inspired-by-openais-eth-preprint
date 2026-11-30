import Paper7.NativeValueAddressDispatch

/-! All address tags have a single finite-control ordinary interpreter on
the polynomial-original-entry interface, including the reported ordinary
root. The hypotheses concern solely the original leaf table calls and
membership predicates; no numerical descendant answer is supplied. -/
noncomputable section
namespace Paper7.NativeValueOracle.Addresses
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation CountCompiler
open CircuitBlocks.Boundary.BlockEntry (digits)
open scoped BigOperators
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1000000

structure Scope where
  Entry:Type
  entry:Entry→Read
  Node:Type
  node:Node→Leaf
  Group:Type
  group:Group→GroupProduct.Job
  Mode:Type
  mode:Mode→ModePool.Anchor
  modeContext:Mode→Files.Word
  allowed:ModePool.Guesses mode→Bool
  stop:(a:Mode)→(mode a).f.Pick
  Partial:Type
  partialNode:Partial→Leaf
  leafContext:Partial→Files.Word
  leafAllowed:(a:Partial)→(partialNode a).assignment→Bool
  endAt:Partial→ℕ
  fits:∀a,endAt a≤2^(partialNode a).n.graph.E
  Probe:Type
  probe:Probe→ModeSample.At
  Jet:Type
  jet:Jet→PublicLagrange.At
  Parent:Type
  parent:Parent→Level

structure SourceTables (S:Scope):Prop where
  entries:Archived.OriginalComputes S.entry
  nodes:Archived.OriginalComputes (Mask.read_ S.node)
  groups:Archived.OriginalComputes (Mask.read_ (GroupProduct.child S.group))
  modes:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs S.mode)))
  leaves:Archived.OriginalComputes (Mask.read_ S.partialNode)
  probes:ProbeDirect.Sources S.probe
  jets:ProbeDirect.Sources (PublicLagrange.query S.jet)
  parent:DirectInterpolation.Sources S.parent
  tupleTest:Prints (ModePool.tupleFile S.mode S.modeContext) (fun u=>[S.allowed u])
  leafTest:Prints (LeafSubset.membership S.partialNode S.leafContext)
    (fun w=>[LeafSubset.tag S.partialNode S.leafAllowed w])

def Scope.leafPrefix (S:Scope):Family:=leaves S.partialNode
    (LeafCursor.cursorFile S.partialNode S.endAt S.fits) (LeafCursor.keep S.partialNode S.endAt)
local infixr:55 " ⋉ "=>Family.join
def Scope.all (S:Scope):Family:=root ⋉ packet ⋉ inherited S.entry ⋉ descendant S.node ⋉ groups S.group ⋉
    modes S.mode S.modeContext S.allowed ⋉ prefix_ S.mode S.stop ⋉ leaves S.partialNode S.leafContext S.leafAllowed ⋉
    S.leafPrefix ⋉ Addresses.probe S.probe ⋉ jets S.jet ⋉ Addresses.parent S.parent

theorem Scope.leafPrefix_fp (S:Scope) (T:SourceTables S) (h:CountsInFP):S.leafPrefix.FP:=
  LeafSubset.ordinary S.partialNode _ _ h T.leaves
    (LeafCursor.membership.reindex (LeafCursor.witness S.partialNode S.endAt S.fits))

theorem Scope.leafPrefix_value (S:Scope) (a:S.Partial):S.leafPrefix.value a=
    RingFiles.block (S.partialNode a).n.scale (S.partialNode a).n.p (S.partialNode a).n.ell ((S.partialNode a).φ
      (∑i:Fin (S.endAt a),NativeCount.assignmentWeight (S.partialNode a).network (digits (S.partialNode a).n.graph.E i.val))):=by
  change RingFiles.block _ _ _ ((S.partialNode a).φ (LeafSubset.sum_ _ _ a))=_
  rw [LeafCursor.range_sum S.partialNode S.endAt S.fits]

theorem all_iff (S:Scope) (T:SourceTables S):S.all.FP ↔ CountsInFP:=by
  change (root ⋉ _).FP ↔ CountsInFP
  constructor
  · intro run_;exact CNFRoot.implies (Family.join_fp _ _ |>.mp run_).1
  intro h
  change S.all.FP
  unfold Scope.all
  simp only [Family.join_fp]
  exact ⟨CNFRoot.fixed_iff.mpr h,ordinary_packet h,inherited_fp S.entry h T.entries,
    Contraction.ordinary_original S.node h T.nodes,GroupProduct.ordinary_original S.group h T.groups,
    ModePool.ordinary S.mode _ _ T.tupleTest h T.modes,ModeCut.ordinary S.mode S.stop h T.modes,
    LeafSubset.ordinary S.partialNode _ _ h T.leaves T.leafTest,S.leafPrefix_fp T h,
    ProbeDirect.ordinary S.probe h T.probes,DirectInterpolation.lagrange_ordinary S.jet h T.jets,
    DirectInterpolation.hermite_ordinary S.parent h T.parent⟩

end Paper7.NativeValueOracle.Addresses
#print axioms Paper7.NativeValueOracle.Addresses.Scope.leafPrefix_value
#print axioms Paper7.NativeValueOracle.Addresses.all_iff
