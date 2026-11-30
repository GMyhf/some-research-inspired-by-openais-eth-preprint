import Paper7.NativeValueCommonOriginal
import Paper7.NativeValueFrameLookup

/-! The same two counting levels and the same outer accepting-path
function handle a whole stack of individually named, variable-length
requests. The ordinary adapter measures and retrieves the addresses in
their actual self-delimiting encoding and returns a framed output list. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
  NormalBarrier.QuotientRecovery Addresses
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 950000

theorem list {A:Files.Word→Bool} (D:Addresses.Family) (one:Post A D.source D.value):
    Post A (sourceList D) (values D):=by
  let n:=List.length (α:=D.Index)
  let src:=sourceList D
  let pos:=fun p:Σxs:List D.Index,Fin (n xs)=>p.1.get p.2
  let ask:=ReplyBlocks.item src n
  let loc:=fun p:Σxs:List D.Index,Fin (n xs)=>(⟨p.1.map D.source,⟨p.2.val,by simpa only [List.length_map] using p.2.isLt⟩⟩:FrameLookup.Lookup)
  have size_:Prints src (fun xs=>tally (n xs)):=by
    apply (FrameLookup.length_.reindex (List.map D.source)).congr
    intro xs;exact congrArg tally (List.length_map ..)
  have input:Prints ask (D.source∘pos):=by
    apply (FrameLookup.item.reindex loc).congr
    intro p;simp only [Function.comp_apply,FrameLookup.value,loc,List.getElem_map,pos,List.get_eq_getElem]
  have item_:Post A ask (fun p=>framed (D.value (pos p))):=
    (Post.before input (reindex one pos)).after ((copy (D.value∘pos)).both (constant _ [])).computes
  apply (Post.many src n (fun xs i=>framed (D.value (xs.get i))) size_ item_).congr
  intro xs
  have positions:(List.finRange xs.length).map xs.get=xs:=(List.ofFn_eq_map (f:=xs.get)).symm.trans (List.ofFn_get _)
  calc
    _ = ((List.finRange xs.length).map xs.get).flatMap (fun a=>framed (D.value a)) := (List.flatMap_map ..).symm
    _ = values D xs := by rw [positions,Addresses.values,flat,List.flatMap_map]

theorem full (S:Scope) (T:SourceTables S):∃O:Input→ℕ,ReductionLanguages.SharpP O ∧ CountCompiler.IsCount O ∧
    OneRound (CountBits.oracle O) Addresses.packet.source Addresses.packet.value ∧
    OneRound (CountBits.oracle O) (Addresses.inherited S.entry).source (Addresses.inherited S.entry).value ∧
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      Relative (CountBits.oracle F) S.all.source S.all.value ∧
      Relative (CountBits.oracle F) (sourceList S.all) (values S.all) ∧
      SpaceFile.Runs (sourceList S.all) (values S.all) ∧
      Relative BoundedSpace.language (sourceList S.all) (values S.all):=by
  obtain ⟨O,sharp,std,local_,inherited_,F,outer,op,runs⟩:=original S T
  have many:=(list S.all op).real F
  have base:=SpaceCount.raw_ordinary O sharp
  have space:=SpaceWindow.result_file _ _ _ many (SpaceCount.raw_relative F outer base)
  exact ⟨O,sharp,std,local_,inherited_,F,outer,runs,many,space,SpaceFile.triple space⟩
end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.list
#print axioms Paper7.NativeValueOracle.Common.full
