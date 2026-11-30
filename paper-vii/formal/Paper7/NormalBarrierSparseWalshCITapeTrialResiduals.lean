import Paper7.NormalBarrierSparseWalshCITapeScoringFiles
import Paper7.NormalBarrierSparseWalshCITapeTrialMachine
import Paper7.NormalBarrierSparseWalshCITapeStoredSums

/-! All trial residuals in the same execution, with their complete
key set and their actual signed values at every test coordinate. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoringRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection SparseRounds
open scoped Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

def Input.coins {t:ℕ} (i:Input t):=transactions i.b i.xs
def Input.keys {t:ℕ} (i:Input t):=KeyedSums.keys (code i.origin t) i.coins
def Input.err {t:ℕ} (i:Input t) (a:Coord i.origin t):=i.b.val a.2-census (ModelProjection.read (selected a.1 i.xs)) a.2
def Input.rows {t:ℕ} (i:Input t):=i.keys.map (fun a=>Files.pair (coord a) (SignedGroup.word (R i.origin t) (i.err a)))
def Input.residuals {t:ℕ} (i:Input t):=Scratch.Map.records i.rows
theorem width_ {α:Type} {s:α→Word} {p:α→Origin} (t:ℕ) (tp:0<t) (held:Computes s (Origin.source∘p)):
    N s (fun a=>width (p a) t):=by
  obtain ⟨_,q,_,_,k⟩:=dims t tp held;exact plus (plus (mul (const s 2) q) k) (const s 1)
theorem input_run (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Input.source t) (fun i=>data t i.coins) Input.residuals := by
  let s:=@Input.source t
  have root:Computes s (Origin.source∘(@Input.origin t)):=(Files.copy s).computes
  let rs:=fun i:Input t=>KeyedSums.entries (code i.origin t) i.coins
  have pos (i:Input t):rs i≠[]:=by
    intro e;have gone:=List.map_eq_nil_iff.mp e
    let z:Fin (seeds i.origin t):=⟨0,Nat.two_pow_pos _⟩
    let a:Coord i.origin t:=(z,z,clear i.origin,⟨0,Nat.two_pow_pos _⟩)
    have h: a∈i.coins.map Prod.fst:=(KeyedSums.occurs _ _ a).mp (full i.b i.xs a)
    rw [gone] at h;exact List.not_mem_nil h
  have fit (i:Input t) (r:SignedGroup.Entry) (hr:r∈rs i):r.1.length=width i.origin t:=by
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp hr;exact (code i.origin t).size u.1
  have run:=ScalarRows.stage s (fun i=>R i.origin t) (fun i=>width i.origin t) rs (R_ t root) (width_ t tp root) pos fit
  refine LinearPipeline.specialize run id (fun _=>rfl) (fun _=>rfl) ?_;intro i
  refine (KeyedSums.output (code i.origin t) _ i.coins).trans ?_
  apply congrArg Scratch.Map.records;apply List.map_congr_left;intro a _
  exact congrArg (fun z=>Files.pair (coord a) (SignedGroup.word (R i.origin t) z)) (value i.b i.xs a.1 a.2)
theorem residualStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Input.source t) Input.packet Input.residuals:=
  LinearPipeline.trans (sources t tp) (input_run t tp)

def evaluating (m:Model) (t:ℕ):Input t:=⟨VectorRows.observed m.p t,m.candidates t⟩
theorem candidates_read (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):
    ModelProjection.read (selected s (m.candidates t))=m.trial t s := by
  funext x;exact (reading s x (m.candidates t)).trans ((KeyedSums.stored (TrialRows.code m.p t) (m.bag t) (s,x)).trans (value_eq m t s x))
theorem trial_residual (m:Model) (t:ℕ) (a:Coord m.p t):(evaluating m t).err a=
    census (fun x=>target m.p.c x-m.trial t a.1 x) a.2 := by
  change locVal a.2-census (ModelProjection.read (selected a.1 (m.candidates t))) a.2=_
  rw [original_value,candidates_read]
  exact (congrFun (congrFun (congrFun (Decoding.observed_sub (H m.p t) (target m.p.c) (m.trial t a.1)) a.2.1)
    (flagAt a.2.2.1)) (numbered (m.p.B t) a.2.2.2)).symm
theorem trial_fit (m:Model) (t:ℕ) (a:Coord m.p t):((evaluating m t).err a).natAbs<2^(K m.p t) := by
  let x:=target m.p.c;let y:=ModelProjection.read m.xs;let j:=a.1
  have v:Decoding.l1 x≤M m.p:=Decoder.bounded_norm _ m.p.v (walsh_bound _)
  have u:Decoding.l1 (m.trial t j)≤Decoding.l1 x+2*Decoding.dist x y:=Decoding.trial_norm _ _ _ _ _ _
  have d:Decoding.dist x y≤M m.p:=m.near
  have room:=Decoding.sub_norm x (m.trial t j)
  have w:Decoding.dist x (m.trial t j)≤4*M m.p:=by omega
  rw [trial_residual];apply fits_norm
  have z:=bucket_bound (H m.p t) (fun i=>x i-m.trial t j i) a.2.1 (flagAt a.2.2.1) (numbered (m.p.B t) a.2.2.2)
  exact (z.trans w).trans_eq (by dsimp only [M];rw [pow_add];ring)
theorem candidate_format (m:Model) (t:ℕ):m.answer t=Scratch.Map.records (evaluating m t).models := by
  simp only [Model.answer,Model.records,Input.models,Input.terms,evaluating,Model.candidates,List.map_map];rfl
theorem packed (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>(evaluating m t).packet) := by
  let a:=fun m:Model=>(evaluating m t).raw;let b:=fun m:Model=>(evaluating m t).models
  have both:=ScoringRows.small t tp
  have sa:MarkedRows.compact Model.source a:=LinearPipeline.compactIndex both.1 (fun m:Model=>evaluating m t)
  have sb:MarkedRows.compact Model.source b:=LinearPipeline.compactIndex both.2 (fun m:Model=>evaluating m t)
  have left:LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>Scratch.Map.records (a m)):=by
    obtain ⟨at_,bt_⟩:=ResidualRows.short_ t tp
    have z:=MarkedRows.half (@ResidualRows.State.source t) (@ResidualRows.State.bankRows t) (@ResidualRows.State.modelRows t) at_ bt_ false
    exact LinearPipeline.specialize z (fun (m:Model)=>m.state t) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  have right:=LinearPipeline.specialize (SparseRounds.candidates t tp) id (fun _=>rfl) (fun _=>rfl) (fun m=>candidate_format m t)
  exact MarkedRows.store left right sa sb
theorem measured (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>(evaluating m t).residuals) :=
  LinearPipeline.trans (packed t tp) (LinearPipeline.specialize (residualStage t tp) (fun (m:Model)=>evaluating m t)
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl))

end Paper7.NormalBarrier.SparseWalshCI.ScoringRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoringRows.measured
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoringRows.trial_fit

