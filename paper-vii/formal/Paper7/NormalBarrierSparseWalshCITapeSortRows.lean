import Paper7.NormalBarrierSparseWalshCITapeTypedSort
import Paper7.NormalBarrierSparseWalshCITapeStageIndex

/-! Sort a bare record file by ordinary computed finite keys. The first
actual row supplies the key width. A separate streaming projection can
retain the first sorted record and write its standard record delimiter. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SortRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation MainUniform MainUniform.Numbers
def setup (row key out:I→Word):MapRows.Spec I:=⟨row,fun r=>Scratch.Map.record (tally (key r).length),
  fun r=>Scratch.Map.record (Files.pair (key r) (out r))⟩
theorem formatted (row key out:I→Word) (xs:List I) (k:ℕ) (live:xs≠[]) (uniform:∀r∈xs,(key r).length=k):
    MapRows.result (setup row key out) xs=TapeFold.file TapeSort.setup k (xs.map (TypedSort.ticket key out)) := by
  have hdr:xs.head?.elim [] (setup row key out).header=Scratch.Map.record (tally k):=by
    cases xs with
    | nil=>exact (live rfl).elim
    | cons r xs=>change Scratch.Map.record (tally (key r).length)=_;rw [uniform r (by simp)]
  rw [MapRows.result,hdr];unfold TapeFold.file RecordScan.file
  apply congrArg (List.append _);simp only [Scratch.Map.records,List.map_map,List.flatMap_map];rfl
theorem stage {α I:Type} (s:α→Word) (row key out:I→Word) (rs:α→List I) (k M:α→ℕ)
    (key_:Computes row key) (data_:Computes row out) (small:MarkedRows.compact s (fun a=>(rs a).map row))
    (width:N s M) (covers:∀a,k a≤M a) (nonempty:∀a,rs a≠[])
    (uniform:∀a,∀r∈rs a,(key r).length=k a) (fit:∀a,∀r∈rs a,(out r).length≤M a):
    LinearPipeline.Stage s (fun a=>Scratch.Map.records ((rs a).map row))
      (fun a=>Scratch.Map.records ((TypedSort.order key (rs a) (k a)).map out)) := by
  let f:=setup row key out
  have h:=MarkedRows.mapped s f rs (TapeGroup.boxed (ShortFiles.length_ key_)) (TapeGroup.boxed (key_.both data_)) small
  have first:=LinearPipeline.specialize h id (fun _=>rfl) (fun _=>rfl) (fun a=>formatted row key out (rs a) (k a) (nonempty a) (uniform a))
  have finish:=TypedSort.stage s k M (fun a=>(rs a).map (TypedSort.ticket key out)) width covers (by
    intro a r hr;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr;exact ⟨uniform a j hj,fit a j hj⟩)
  exact LinearPipeline.trans first (LinearPipeline.specialize finish id (fun _=>rfl) (fun _=>rfl) (fun a=>TypedSort.output key out (rs a) (k a)))
def first:MapRows.Spec Word:=⟨id,Scratch.Map.record,fun _=>[]⟩
theorem firstStage {α:Type} (src:α→Word) (rs:α→List Word) (small:MarkedRows.compact src rs) (pos:∀a,rs a≠[]):
    LinearPipeline.Stage src (fun a=>Scratch.Map.records (rs a)) (fun a=>Scratch.Map.record ((rs a).headD [])) := by
  have h:=MarkedRows.mapped src first rs (TapeGroup.boxed (Files.copy id).computes) (constant _ []).computes (by simpa [first] using small)
  refine LinearPipeline.specialize h id (fun _=>rfl) (fun a=>by simp [MapRows.file,first]) ?_;intro a
  cases z:rs a with
  | nil=>exact (pos a z).elim
  | cons x xs=>simp [MapRows.result,first,z]

end Paper7.NormalBarrier.SparseWalshCI.SortRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.SortRows.stage

