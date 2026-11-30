import Paper7.NormalBarrierSparseWalshCITapeRankBank

/-! Rank all checked proposals in the physical residual bank and keep
the demanded 2k rows on each seed. Every phase costs linear large-file
volume times a polynomial in the compact source. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier QuotientRecovery MainUniform MainUniform.Numbers TapeSeed MomentRows VectorRows GuessRow
set_option maxRecDepth 8000

def vecSize (p:Origin) (t:ℕ):=2*VectorRows.width p t+slots p t+1
def tagSize (p:Origin) (t:ℕ):=2*p.source.length+seeds p t+1
def gainSize (p:Origin) (t:ℕ):=2*(2*tagSize p t+p.v+1)+R p t+1
def rowSize (p:Origin) (t:ℕ):=2*tagSize p t+4*BinaryCap.W p t+gainSize p t+3
theorem label_size {t:ℕ} (p:Origin) (s:Fin (seeds p t)):(label p t s).length=tagSize p t:=by
  simp only [label,NativeDfsLeaf.Product.pair_size,cell_size,tagSize]
theorem vec_size {t:ℕ} (r:Job t):(GuessRow.file r).length=vecSize r.p t:=by
  simp only [GuessRow.file,vectorRow,NativeDfsLeaf.Product.pair_size,VectorRows.size,VectorDigits.as_bank,Words.size,slots,vecSize]
theorem pkt_size {t:ℕ} (r:Job t):(Quota.file (keptRow r)).length=rowSize r.p t:=by
  rw [Quota.rowLength];simp only [keptRow,payload,modelKey,NativeDfsLeaf.Product.pair_size,label_size,ShiftVector.size,
    SignedGroup.word,encode_length,rowSize,gainSize]
theorem bills (t:ℕ) (tp:0<t):
    N (@Case.source t) (fun c=>vecSize c.origin t) ∧ N (@Case.source t) (fun c=>span c.origin t) ∧
    N (@Case.source t) (fun c=>rowSize c.origin t) := by
  let s:=@Case.source t;let p:=@Case.origin t
  have own:Computes s (Origin.source∘p):=(copy s).computes
  obtain ⟨key,sv⟩:=VectorRows.widths t tp own
  obtain ⟨b,q,_,_,_⟩:=dims t tp own
  have d:=own.then_ ((degree_ t).reindex p);have w:=R_ t own;have v:=own.then_ (padded_.reindex p)
  have size:N s (fun c=>tagSize c.origin t):=plus (plus (mul (const s 2) (ShortFiles.length_ own)) q) (const s 1)
  have gain:N s (fun c=>gainSize c.origin t):=plus (plus (mul (const s 2) (plus (plus (mul (const s 2) size) v) (const s 1))) w) (const s 1)
  have cap:=own.then_ ((BinaryCap.capacity t tp).reindex p)
  exact ⟨plus (plus (mul (const s 2) key) sv) (const s 1),plus (plus b (const s 1)) (plus w d),
    plus (plus (plus (mul (const s 2) size) (mul (const s 4) cap)) gain) (const s 3)⟩
theorem mapStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) (fun c=>c.b.output) Case.pending := by
  have fit (c:Case t) (r:Job t) (h:r∈c.jobs):((setup t).row r).length≤vecSize c.origin t:=by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp h;exact (vec_size (c.job x)).le
  obtain ⟨head_,emit_⟩:=short t tp
  have u:=LinearPipeline.mapStage (@Case.source t) (setup t) (@Case.jobs t) _ head_ emit_ (bills t tp).1 fit
  have a:(fun c:Case t=>MapRows.file (setup t) c.jobs)=(fun c=>c.b.output):=funext source
  have b:(fun c:Case t=>MapRows.result (setup t) c.jobs)=Case.pending:=funext sent
  rw [a,b] at u;exact u
theorem sortStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) Case.pending (fun c=>Quota.source c.ordered) := by
  let xs:=fun c:Case t=>c.b.keys.map c.ticket
  let k:=fun c:Case t=>span c.origin t;let m:=fun c:Case t=>k c+rowSize c.origin t
  obtain ⟨_,kw,rw_⟩:=bills t tp
  have two (c:Case t) (r:TapeRadix.Record_) (h:r∈xs c):r.1.length=k c ∧ r.2.length≤m c:=by
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
    change (sortkey (c.job a)).length=_ ∧ (Quota.file (keptRow (c.job a))).length≤_
    rw [pkt_size];exact ⟨key_length _,Nat.le_add_left ..⟩
  have u:=TypedSort.stage (@Case.source t) k m xs (plus kw rw_) (fun _=>Nat.le_add_right ..) two
  have done_:(fun c:Case t=>TapeSort.output (k c) (xs c))=(fun c=>Quota.source c.ordered):=funext sorted
  rw [done_] at u;exact u
theorem chosenStage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) (fun c=>Quota.source c.ordered) Case.answer := by
  have fit (c:Case t) (r:Quota.Row) (h:r∈c.ordered):(Quota.file r).length≤rowSize c.origin t:=by
    have list_:c.ordered=(RankLayout.sequence c.weight).map (keptRow∘c.job):=by
      simp only [Case.ordered,Case.groups,List.flatMap_map,RankLayout.sequence,List.map_flatMap,Quota.Group.rows,Quota.block,List.map_map,Function.comp_def];rfl
    rw [list_] at h;obtain ⟨a,_,rfl⟩:=List.mem_map.mp h;exact (pkt_size (c.job a)).le
  have u:=Quota.stage (@Case.source t) _ (@Case.ordered t) (bills t tp).2.2 fit
  have done_:Quota.result∘(@Case.ordered t)=Case.answer:=funext quota
  rw [done_] at u;exact u
theorem selected (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Case.source t) (fun c=>c.b.output) Case.answer :=
  LinearPipeline.trans (LinearPipeline.trans (mapStage t tp) (sortStage t tp)) (chosenStage t tp)

end Paper7.NormalBarrier.SparseWalshCI.RankRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.selected

