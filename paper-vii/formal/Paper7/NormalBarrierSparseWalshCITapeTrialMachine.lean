import Paper7.NormalBarrierSparseWalshCITapeLiveModel
import Paper7.NormalBarrierSparseWalshCITapeStageIndex

/-! One real multitape stage produces every signed trial model from the
input containing the original measured bank and the stored current model. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.SparseRounds
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows VectorRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def Model.records (m:Model) (t:ℕ):=(m.keys t).map (fun i=>Files.pair (TrialRows.key i) (SignedGroup.word (R m.p t) (m.value t i)))
def Model.answer (m:Model) (t:ℕ):=Scratch.Map.records (m.records t)
theorem residualStage (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>(m.residual t).file):=
  LinearPipeline.specialize (ResidualRows.stage t tp) (fun (m:Model)=>m.state t) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
theorem vectorStage (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>(m.residual t).file) (fun m=>(m.residual t).output):=
  LinearPipeline.specialize (VectorRows.stage t tp) (fun (m:Model)=>m.residual t) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
theorem updateStage (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>(m.residual t).output) (fun m=>TrialRows.data t (m.increments t)):=
  LinearPipeline.specialize (RankRow.selected t tp) (fun (m:Model)=>m.rank t) (fun _=>rfl) (fun _=>rfl) (fun m=>TrialRows.file (m.rank t))
theorem allUpdates (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>TrialRows.data t (m.increments t)):=
  LinearPipeline.trans (residualStage t tp) (LinearPipeline.trans (vectorStage t tp) (updateStage t tp))
theorem oldStage (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>TrialRows.data t (TrialRows.baseline t m.xs)):=by
  let x:=fun m:Model=>(m.state t).bankRows;let y:=fun m:Model=>(m.state t).modelRows
  obtain ⟨a,b⟩:=ResidualRows.short_ t tp
  have smallX:MarkedRows.compact Model.source x:=LinearPipeline.compactIndex a (fun (m:Model)=>m.state t)
  have smallY:MarkedRows.compact Model.source y:=LinearPipeline.compactIndex b (fun (m:Model)=>m.state t)
  have h:LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>Scratch.Map.records (y m)):=MarkedRows.half _ x y smallX smallY true
  exact LinearPipeline.trans h (TrialRows.copyStage Model.source t Model.p Model.xs smallY)
theorem tickets (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>TrialRows.data t (m.bag t)) := by
  have h:=LinearPipeline.append (oldStage t tp) (allUpdates t tp)
  exact LinearPipeline.specialize h id (fun _=>rfl) (fun _=>rfl) (fun m=>(TrialRows.data_append t _ _).symm)
theorem keyWidth_ {α:Type} {s:α→Word} {p:α→Origin} (t:ℕ) (held:Computes s (Origin.source∘p)):
    N s (fun x=>TrialRows.width (p x) t) := by
  let d:=const s 2;let u:=const s 1
  have tag:=plus (plus (mul d (ShortFiles.length_ held)) (held.then_ ((order_ t).reindex p))) u
  exact plus (plus (mul d tag) (held.then_ (padded_.reindex p))) u
theorem consolidated (t:ℕ):LinearPipeline.Stage Model.source (fun m=>TrialRows.data t (m.bag t)) (fun m=>m.answer t) := by
  let s:=Model.source
  have held:Computes s (Origin.source∘Model.p):=(copy s).computes
  let rs:=fun m:Model=>KeyedSums.entries (TrialRows.code m.p t) (m.bag t)
  have pos (m:Model):rs m≠[]:=fun h=>nonempty m t (List.map_eq_nil_iff.mp h)
  have fit (m:Model) (r:SignedGroup.Entry) (hr:r∈rs m):r.1.length=TrialRows.width m.p t:=by
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hr;exact TrialRows.size v.1
  have run:=ScalarRows.stage s (fun m=>R m.p t) (fun m=>TrialRows.width m.p t) rs (R_ t held) (keyWidth_ t held) pos fit
  exact LinearPipeline.specialize run id (fun _=>rfl) (fun _=>rfl) (fun m=>KeyedSums.output (TrialRows.code m.p t) (R m.p t) (m.bag t))
theorem candidates (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>m.answer t):=
  LinearPipeline.trans (tickets t tp) (consolidated t)
end Paper7.NormalBarrier.SparseWalshCI.SparseRounds
#print axioms Paper7.NormalBarrier.SparseWalshCI.SparseRounds.candidates

