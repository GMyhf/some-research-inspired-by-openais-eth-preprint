import Paper7.MainUniformSparseLeafBatch
import Paper7.MainUniformPhysicalCompiler

/-! Append every terminal's exact jet term in the common gate space,
derive widths and predecessor addresses from the actual byte streams,
and lower the folded result to one ordinary scalar circuit file. -/
noncomputable section
namespace Paper7.MainUniform.SparseJet.Job
open SparseRaw ScheduledLeaf MarkedIncidence Postfix JetCompilation Numbers
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Storage NativeValueOracle.Capped WorkTape SumDispatch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {k:ℕ}
def first (p:Job k):At k:=⟨p,⟨0,p.count_pos⟩⟩
theorem code:Computes (packed (k:=k)) (Writer.Job.file∘task):=by
  let seed:=fun p:Job k=>(actual (first p)).leaf
  have seedRequest:Computes packed (src∘first (k:=k)):=(copy packed).computes.second.both (const packed 0)
  have prepared:=seedRequest.then_ ((leafSource (k:=k)).reindex first)
  have formed:Computes packed (MarkedIncidence.Source.input∘seed):=prepared.then_ (Large.header.reindex (actual∘first))
  have order_:Numbers.N packed (J (k:=k)):=formed.then_ (MarkedIncidence.Source.order_.reindex seed)
  have wide_:Numbers.N packed (W (k:=k)):=formed.then_ (MarkedIncidence.Source.word.reindex seed)
  have ports:Numbers.N packed (fun p:Job k=>p.n*2):=formed.then_ ((MarkedIncidence.Source.arg 0).reindex seed)
  let lookup:=key (packed (k:=k)) (n:=nleaf)
  have query:Computes lookup (fun z=>(z.1.one z.2).file):=
    ClausePrefix.Raw.getFin (fun z:At k=>fun i=>(z.1.one i).file) Sigma.snd
      (copy lookup).computes.first.first (copy lookup).computes.second
  have c:Numbers.N packed (nleaf (k:=k)):=(copy packed).computes.second.then_ count_
  have folded:Computes packed (fun p:Job k=>p.term_.file):=
    Postfix.fold_ packed J nleaf (fun _=>false) _ one c (constant packed [false]).computes
      (JetTerms.blank order_ wide_ (fun p=>Nat.zero_lt_two.trans_le p.width)) query
  have digits:Numbers.N packed (B (k:=k)):=Schedule.log_ packed _ (fun _=>Nat.succ_pos _)
    (plus (plus ports (mul folded.first (Writer.stride_ order_))) (const packed 1))
  exact (order_.both (wide_.both (digits.both (ports.both ((const packed 0).both (constant packed []).computes))))).both folded
theorem compiled (k2:2≤k):Priced (scale (k:=k)) raw output:=
  read_after (batch k2) bound (code.then_ (Writer.Job.computed.reindex task))
theorem gates (p:Job k):p.rows_.length≤p.output.length:=by
  change _≤(pair _ p.task.body).length
  rw [NativeDfsLeaf.Product.pair_size];have h:=MarkedIncidence.Source.gate_bytes p.B p.rows_
  change p.rows_.length≤p.task.body.length at h;omega
theorem clock (k2:2≤k):∃D:Decider,∃o:Fin D.k,∃a d:ℕ,∀p:Job k,let b:=a*(p.scale+1)^d
    ∃t≤b,FileCall.Returns D o (Fields.word p.raw) (Fields.word p.output) t b ∧ p.rows_.length≤b ∧ p.Correct:=by
  obtain ⟨D,o,C,i,run⟩:=compiled k2;obtain ⟨H,j,printed⟩:=WorkTape.size (compiled k2) bound
  have poly:PolyBound (fun n=>C*(n+1)^i+H*(n+1)^j):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨a,d,tot⟩:=poly;refine ⟨D,o,a,d,?_⟩;intro p;obtain ⟨t,ht,yes⟩:=run p
  have h:C*(p.scale+1)^i≤a*(p.scale+1)^d:=(Nat.le_add_right ..).trans (tot p.scale)
  have byte:H*(p.scale+1)^j≤a*(p.scale+1)^d:=(Nat.le_add_left ..).trans (tot p.scale)
  exact ⟨t,ht.trans h,space_mono yes h,p.gates.trans ((printed p).trans byte),p.correct⟩
end Paper7.MainUniform.SparseJet.Job
#print axioms Paper7.MainUniform.SparseJet.Job.clock
