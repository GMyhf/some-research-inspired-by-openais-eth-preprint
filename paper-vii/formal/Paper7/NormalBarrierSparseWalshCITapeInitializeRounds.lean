import Paper7.NormalBarrierSparseWalshCITapeRoundVolume
import Paper7.NormalBarrierSparseWalshCITapeCountPrefix

/-! The first ordinary tape state is made from the original GUV and
Walsh bank. Its raw prefix counts precisely twice the prepared
dimension plus one. No measurements or reconstruction model are part
of the initial circuit input. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RoundStart
open QuadraticVerifier QuotientRecovery TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers CircuitLanguages CircuitLanguages.Preparation
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
attribute [local irreducible] MomentRows.order MomentRows.locVal
def count (p:Origin):=p.v+p.v+1
def file {t:ℕ} (r:MomentRows.Input t):=record r.a r.z
def stamp (t:ℕ):MapRows.Spec (MomentRows.Input t):=⟨file,fun r=>tally (count r.p)++[false],
  fun r=>Scratch.Map.record (MarkedRows.tagged false (file r))⟩
def jobs (p:Origin) (t:ℕ):= (MomentRows.order p t).map (fun a=>(⟨p,a,locVal a⟩:MomentRows.Input t))
def entries (p:Origin) (t:ℕ):=(MomentRows.order p t).map (fun a=>record a (locVal a))
def empty (p:Origin) (t:ℕ):=MarkedRows.packet (entries p t) []
theorem count_ {α:Type} {s:α→Word} {p:α→Origin} (held:Computes s (Origin.source∘p)):N s (count∘p) :=
  let width:=held.then_ (padded_.reindex p)
  plus (plus width width) (const s 1)
theorem src (t:ℕ):Computes (@file t) (Origin.source∘(@MomentRows.Input.p t)):=(Files.copy (@file t)).computes.first.first
theorem header (t:ℕ):Computes (@file t) (stamp t).header:=(count_ (src t)).append (constant _ [false]).computes
theorem emit (t:ℕ):Computes (@file t) (stamp t).emit:=
  TapeGroup.boxed ((constant _ [false]).computes.append (Files.copy (@file t)).computes)
theorem input (p:Origin) (t:ℕ):MapRows.file (stamp t) (jobs p t)=MomentRows.bank p t:=by simp only [MapRows.file,jobs,MomentRows.bank,List.map_map];rfl
theorem output (p:Origin) (t:ℕ):MapRows.result (stamp t) (jobs p t)=CountPrefix.frame (count p) (empty p t):=by
  have pos:(MomentRows.order p t)≠[]:=VectorRows.nonempty (VectorRows.observed p t)
  unfold MapRows.result jobs empty entries MarkedRows.packet MarkedRows.stream CountPrefix.frame
  cases eq_:MomentRows.order p t with
  | nil=>exact (pos eq_).elim
  | cons a xs=>
    simp only [List.map_cons,List.head?_cons,Option.elim_some,List.flatMap_cons,List.map_nil,Scratch.Map.records,
      List.flatMap_nil,List.append_nil,List.flatMap_map]
    simp only [stamp,file,List.append_assoc,List.cons_append,List.nil_append]
theorem small (t:ℕ) (tp:0<t):MarkedRows.compact Origin.source (fun p=>(jobs p t).map (@file t)) := by
  obtain ⟨g,_⟩:=ResidualRows.short_ t tp
  let initial:=fun p:Origin=>(⟨VectorRows.observed p t,[]⟩:ResidualRows.State t)
  have size:=LinearPipeline.compactIndex g initial
  obtain ⟨A,e,h⟩:=size;refine ⟨A,e,?_⟩;intro p r hr;apply h p r
  change r∈(MomentRows.order p t).map (fun a=>record a (locVal a))
  simpa only [jobs,List.map_map,Function.comp_def,file] using hr
theorem format (t:ℕ) (tp:0<t):LinearPipeline.Stage Origin.source (fun p=>MomentRows.bank p t) (fun p=>CountPrefix.frame (count p) (empty p t)) :=
  LinearPipeline.specialize (MarkedRows.mapped Origin.source (stamp t) (fun p=>jobs p t) (header t) (emit t) (small t tp))
    id (fun _=>rfl) (fun p=>input p t) (fun p=>output p t)
theorem original (t:ℕ) (tp:0<t):LinearPipeline.Fast Origin.source (fun p=>CountPrefix.frame (count p) (empty p t)) (fun p=>2^(p.B t)):=
  LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (physical_bank t tp) (format t tp)
end Paper7.NormalBarrier.SparseWalshCI.RoundStart
#print axioms Paper7.NormalBarrier.SparseWalshCI.RoundStart.original
