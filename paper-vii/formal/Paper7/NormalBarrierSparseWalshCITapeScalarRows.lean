import Paper7.NormalBarrierSparseWalshCITapeKeyedSums
import Paper7.NormalBarrierSparseWalshCITapeVectorMachine

/-! A file of bare signed transactions can be reduced directly. The sort
width is obtained from the first actual transaction on the tape. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScalarRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers
abbrev E:=SignedGroup.Entry
def raw (w:ℕ) (e:E):=Files.pair e.1 (SignedGroup.word w e.2)
def data (w:ℕ) (xs:List E):=Scratch.Map.records (xs.map (raw w))
def rows (w:ℕ) (xs:List E):=xs.map (fun r=>(w,r))
def setup:MapRows.Spec (ℕ×E):=⟨fun r=>raw r.1 r.2,fun r=>Scratch.Map.record (tally r.2.1.length),
  fun r=>Scratch.Map.record (Files.pair r.2.1 (raw r.1 r.2))⟩
theorem local_ :Computes setup.row setup.header ∧ Computes setup.row setup.emit := by
  have h:Computes setup.row setup.row:=(copy setup.row).computes
  have k:Computes setup.row (fun r=>r.2.1):=h.first
  exact ⟨TapeGroup.boxed (ShortFiles.length_ k),TapeGroup.boxed (k.both h)⟩
theorem source_eq (w:ℕ) (xs:List E):MapRows.file setup (rows w xs)=data w xs:=by
  simp only [MapRows.file,rows,data,List.map_map];rfl
theorem sent (w k:ℕ) (xs:List E) (pos:xs≠[]) (width:∀r∈xs,r.1.length=k):
    MapRows.result setup (rows w xs)=SignedGroup.source w k xs := by
  have h:(rows w xs).head?.elim [] setup.header=Scratch.Map.record (tally k):=by
    cases xs with
    | nil=>exact (pos rfl).elim
    | cons r l=>change Scratch.Map.record (tally r.1.length)=_;rw [width r (by simp)]
  rw [MapRows.result,h];unfold SignedGroup.source TapeFold.file RecordScan.file
  apply congrArg (List.append _)
  simp only [rows,List.flatMap_map,Scratch.Map.records,List.map_map]
  rfl
theorem stage {α:Type} (src:α→Word) (w k:α→ℕ) (xs:α→List E) (ww:N src w) (kk:N src k)
    (pos:∀p,xs p≠[]) (width:∀p,∀r∈xs p,r.1.length=k p):
    LinearPipeline.Stage src (fun p=>data (w p) (xs p)) (fun p=>SignedGroup.result (w p) (k p) (xs p)) := by
  let M:=fun p=>2*k p+w p+1
  have short:N src M:=plus (plus (mul (const src 2) kk) ww) (const src 1)
  have small:∀p,∀r∈rows (w p) (xs p),(setup.row r).length≤M p:=by
    intro p r hr;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
    change (Files.pair a.1 (SignedGroup.word (w p) a.2)).length≤_
    simp only [NativeDfsLeaf.Product.pair_size,SignedGroup.word,encode_length,width p a ha];exact le_rfl
  have first:=LinearPipeline.mapStage src setup (fun p=>rows (w p) (xs p)) M local_.1 local_.2 short small
  rw [show (fun p=>MapRows.file setup (rows (w p) (xs p)))=_ from funext (fun p=>source_eq (w p) (xs p)),
      show (fun p=>MapRows.result setup (rows (w p) (xs p)))=_ from funext (fun p=>sent (w p) (k p) (xs p) (pos p) (width p))] at first
  exact LinearPipeline.trans first (LinearPipeline.signedStage src w k xs ww kk width)

end Paper7.NormalBarrier.SparseWalshCI.ScalarRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScalarRows.stage

