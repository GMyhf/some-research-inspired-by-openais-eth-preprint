import Paper7.NormalBarrierSparseWalshCITapeSurvivingRows
import Paper7.NormalBarrierSparseWalshCITapeSortRows

/-! The numerical k-pruning pass ranks actual signed coefficient words
and streams the first k records through a binary saturating counter. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TrimRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

structure Row (t:ℕ) where
  p:Origin
  x:X p.v
  z:ℤ
  fit:z.natAbs<2^(K p t)
def file {t:ℕ} (r:Row t):=ModelProjection.file t (ModelProjection.term [] (r.x,r.z))
def rev {t:ℕ} (r:Row t):=2^(R r.p t)-1-r.z.natAbs
def key {t:ℕ} (r:Row t):=BitStream.low (R r.p t) (rev r) []
def cap (p:Origin) (t:ℕ):Fin (2^(BinaryCap.W p t)):=⟨p.k,(by have h:=BinaryCap.small p t;omega)⟩
def quota {t:ℕ} (r:Row t):Quota.Row:=⟨[],BinaryCap.W r.p t,cap r.p t,file r⟩
def payload {t:ℕ} (r:Row t):=Quota.file (quota r)
theorem root (t:ℕ):Computes (@file t) (Origin.source∘(@Row.p t)):=(Files.copy (@file t)).computes.first.first.first
theorem magnitude (t:ℕ):Words.Out (@file t) (fun r=>R r.p t) (fun r=>(r.z.natAbs:ℤ)):=
  SignedTape.abs_ (GuessRow.small t (root t)) (Files.copy (@file t)).computes.second (fun r=>r.fit)
theorem complement {α:Type} {s:α→Word} {w n:α→ℕ} (ww:N s w) (positive:∀a,0<w a)
    (val:Words.Out s w (fun a=>(n a:ℤ))) (room:∀a,n a<2^w a):
    Computes s (fun a=>BitStream.low (w a) (2^(w a)-1-n a) []) := by
  have one:Words.Out s w (fun _=>-1):=SignedLiteral.negOne positive ww
  apply (Words.arithmetic s _ _ _ .sub one val).congr;intro a
  rw [←encode_cast];apply congrArg (encode _)
  simp only [Words.operation,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast,RankRow.residue _ _ (room a)]
theorem room {t:ℕ} (r:Row t):r.z.natAbs<2^(R r.p t):=r.fit.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [K,R];omega))
theorem key_ (t:ℕ):Computes (@file t) key:=complement (R_ t (root t)) (fun _=>Nat.succ_pos _) (magnitude t) room
theorem pay (t:ℕ) (tp:0<t):Computes (@file t) payload := by
  let s:=@file t;let p:=@Row.p t
  have src:=root t
  have w:=src.then_ ((BinaryCap.capacity t tp).reindex p)
  have c:=src.then_ ((BinaryCap.clipped t tp).reindex p)
  exact (constant s []).computes.both (w.both (c.both (Files.copy s).computes))

structure Case (t:ℕ) where
  p:Origin
  xs:List (X p.v)
  val:X p.v→ℤ
  fit:∀x,(val x).natAbs<2^(K p t)
  nonempty:xs≠[]
def Case.source {t:ℕ} (c:Case t):=c.p.source
def Case.job {t:ℕ} (c:Case t) (x:X c.p.v):Row t:=⟨c.p,x,c.val x,c.fit x⟩
def Case.jobs {t:ℕ} (c:Case t):=c.xs.map c.job
def Case.input {t:ℕ} (c:Case t):=Scratch.Map.records (c.jobs.map file)
def Case.order {t:ℕ} (c:Case t):=TypedSort.order (key∘c.job) c.xs (R c.p t)
def Case.ordered {t:ℕ} (c:Case t):=c.order.map (fun i=>quota (c.job i))
def Case.kept {t:ℕ} (c:Case t):=c.order.take c.p.k
def Case.answer {t:ℕ} (c:Case t):=Scratch.Map.records (c.kept.map (file∘c.job))
def size (p:Origin) (t:ℕ):=4*BinaryCap.W p t+ResidualRows.termSize p t 0+3
theorem rowSize {t:ℕ} (r:Row t):(payload r).length=size r.p t := by
  rw [payload,Quota.rowLength];change 2*0+4*BinaryCap.W r.p t+(file r).length+3=_
  rw [show (file r).length=ResidualRows.termSize r.p t 0 from ResidualRows.term_size ..];simp [size]
theorem dims (t:ℕ) (tp:0<t):N (@Case.source t) (fun c=>size c.p t) ∧ N (@Case.source t) (fun c=>ResidualRows.termSize c.p t 0) := by
  let s:=@Case.source t;let p:=@Case.p t
  have held:Computes s (Origin.source∘p):=(Files.copy s).computes
  have w:=held.then_ ((BinaryCap.capacity t tp).reindex p)
  have v:=ResidualRows.termWidth t held (const s 0)
  exact ⟨plus (plus (mul (const s 4) w) v) (const s 3),v⟩
theorem small (t:ℕ) (tp:0<t):MarkedRows.compact (@Case.source t) (fun c=>c.jobs.map file):=by
  apply MarkedRows.bounded (dims t tp).2;intro c r hr
  obtain ⟨j,h,rfl⟩:=List.mem_map.mp hr;obtain ⟨x,_,rfl⟩:=List.mem_map.mp h;exact (ResidualRows.term_size ..).le
theorem sorted {t:ℕ} (c:Case t):TypedSort.order key c.jobs (R c.p t)=c.order.map c.job:=by
  have map_ {I J:Type} (f:J→Word) (g:I→J) (xs:List I) (n:ℕ):TypedSort.order f (xs.map g) n=(TypedSort.order (f∘g) xs n).map g:=by
    induction n with | zero=>rfl | succ n ih=>simp only [TypedSort.order,ih,List.map_append,List.filter_map,TypedSort.bit,Function.comp_def]
  exact map_ .. 
theorem sorted_file {t:ℕ} (c:Case t):Scratch.Map.records ((TypedSort.order key c.jobs (R c.p t)).map payload)=Quota.source c.ordered:=by
  rw [sorted];simp only [Quota.source,Case.ordered,List.map_map];rfl
theorem sortedStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) Case.input (fun c=>Quota.source c.ordered):=by
  let s:=@Case.source t;have h:=dims t tp
  have enough (c:Case t):R c.p t≤size c.p t:=by dsimp [size,ResidualRows.termSize];omega
  have uniform (c:Case t) (r:Row t) (hr:r∈c.jobs):(key r).length=R c.p t:=by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hr;simp only [key,BitStream.low_length,List.length_nil,Nat.add_zero];rfl
  have fit (c:Case t) (r:Row t) (hr:r∈c.jobs):(payload r).length≤size c.p t:=by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hr;exact (rowSize ..).le
  have non (c:Case t):c.jobs≠[]:=fun e=>c.nonempty (List.map_eq_nil_iff.mp e)
  have run:=SortRows.stage s (@file t) key payload (@Case.jobs t) (fun c=>R c.p t) (fun c=>size c.p t)
    (key_ t) (pay t tp) (small t tp) h.1 enough non uniform fit
  exact LinearPipeline.specialize run id (fun _=>rfl) (fun _=>rfl) sorted_file
theorem kept {t:ℕ} (c:Case t):Quota.result c.ordered=c.answer := by
  have blocks:c.ordered=Quota.block [] (BinaryCap.W c.p t) (cap c.p t) (c.order.map (file∘c.job)):=by
    simp only [Case.ordered,Quota.block,List.map_map];rfl
  rw [Quota.result,blocks,Quota.take]
  change Scratch.Map.records ((c.order.map (file∘c.job)).take (c.p.k-0))=_
  rw [Nat.sub_zero,←List.map_take];rfl
attribute [local irreducible] Case.order

theorem cutStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) (fun c=>Quota.source c.ordered) Case.answer:=by
  have fit (c:Case t) (r:Quota.Row) (hr:r∈c.ordered):(Quota.file r).length≤size c.p t:=by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hr;exact (rowSize (c.job x)).le
  have cut:=Quota.stage (@Case.source t) (fun c=>size c.p t) (@Case.ordered t) (dims t tp).1 fit
  exact LinearPipeline.specialize cut id (fun _=>rfl) (fun _=>rfl) kept
theorem stage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) Case.input Case.answer:=
  LinearPipeline.trans (sortedStage t tp) (cutStage t tp)
end Paper7.NormalBarrier.SparseWalshCI.TrimRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.TrimRows.stage

