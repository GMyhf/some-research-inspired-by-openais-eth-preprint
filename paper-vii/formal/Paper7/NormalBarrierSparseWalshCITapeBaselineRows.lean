import Paper7.NormalBarrierSparseWalshCITapeTrialEntries
import Paper7.NormalBarrierSparseWalshCITapeProjectionMass
import Paper7.NormalBarrierSparseWalshCITapeMarkedRows

/-! Copy each current model coefficient into each seed's trial dictionary.
All label cells are generated from the circuit record and a counted seed,
and the signed word and full frequency are taken from the source row. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TrialRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers CircuitLanguages CircuitLanguages.Preparation
open ModelProjection
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def copied {t:ℕ} (a:Spot t):=Scratch.Map.record (Files.pair (modelKey a.1.p t a.2 a.1.x) (SignedGroup.word (R a.1.p t) a.1.z))
def copies (t:ℕ) (r:Term):=(List.ofFn (fun s:Fin (seeds r.p t)=>copied (⟨r,s⟩:Spot t))).flatten
def copyRow (t:ℕ):MapRows.Spec Term:=⟨ModelProjection.file t,fun _=>[],copies t⟩
theorem copyLocal (t:ℕ):Computes (ModelProjection.file t) (copies t) := by
  let s:=@context t;let p:=fun d:Spot t=>d.1.p
  let src:=ModelProjection.file t
  have file_:Computes s (fun a=>src a.1):=(copy s).computes.first
  have held:Computes s (Origin.source∘p):=file_.first.first.first
  have idx:N s (fun a=>a.2.val):=(copy s).computes.second
  have amount:=held.then_ ((order_ t).reindex p)
  have id_:Computes s (fun a=>cell (seeds a.1.p t) a.2.val):=Labels.store_cell s _ _ (fun a=>a.2.isLt.le) amount idx
  have out:Computes s copied:=TapeGroup.boxed (((held.both id_).both file_.first.second).both file_.second)
  have root:Computes src (Origin.source∘Term.p):=(copy src).computes.first.first.first
  exact Records.joined_ src (fun r=>seeds r.p t) (fun r i=>copied (⟨r,i⟩:Spot t)) (root.then_ ((order_ t).reindex Term.p)) out
theorem copyData {p:Origin} (t:ℕ) (e:X p.v×ℤ):
    copies t (ModelProjection.term [] e)=data t (List.ofFn (fun s:Fin (seeds p t)=>trial s e)) := by
  simp only [copies,data,ScalarRows.data,KeyedSums.entries,List.map_ofFn,Scratch.Map.records,List.flatMap_def];rfl
theorem duplicates {p:Origin} (t:ℕ) (xs:List (X p.v×ℤ)):
    (xs.map (ModelProjection.term [])).flatMap (copies t)=data t (baseline t xs) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>change copies t (ModelProjection.term [] a)++(xs.map (ModelProjection.term [])).flatMap (copies t)=
                         data t ((List.ofFn (fun s:Fin (seeds p t)=>trial s a))++baseline t xs)
                  rw [copyData,ih,data_append]
theorem copyStage {α:Type} (s:α→Word) (t:ℕ) (p:α→Origin) (xs:(a:α)→List (X (p a).v×ℤ))
    (small:MarkedRows.compact s (fun a=>((xs a).map (ModelProjection.term [])).map (ModelProjection.file t))):
    LinearPipeline.Stage s (fun a=>Scratch.Map.records (((xs a).map (ModelProjection.term [])).map (ModelProjection.file t)))
      (fun a=>data t (baseline t (xs a))) := by
  let rs:=fun a=>(xs a).map (ModelProjection.term [])
  have run:=MarkedRows.mapped s (copyRow t) rs (constant _ []).computes (copyLocal t) small
  have at_ (a:α):MapRows.result (copyRow t) (rs a)=data t (baseline t (xs a)):=
    (MarkedRows.items _ _ (fun _=>rfl)).trans (duplicates t (xs a))
  rw [funext at_] at run;exact run

end Paper7.NormalBarrier.SparseWalshCI.TrialRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.TrialRows.copyStage

