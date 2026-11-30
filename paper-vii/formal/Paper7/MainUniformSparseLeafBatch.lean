import Paper7.MainUniformSparseJet
import Paper7.MainUniformPricedBatch

/-! The complete terminal-mask file is read by a physical batch controller.
Each callback derives its ragged rows, physical copy formula, label layout,
mismatch terms and Hermite expression from its own selected mask. -/
noncomputable section
namespace Paper7.MainUniform.SparseJet.Job
open MainSparse SparseRaw SparseTerminal ScheduledLeaf MarkedIncidence Postfix JetCompilation
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Storage NativeValueOracle.Capped Numbers WorkTape SumDispatch
variable {k:ℕ}
def raw (p:Job k):Word:=p.source
def ctx (p:Job k):Word:=pair p.table p.source
def scale (p:Job k):ℕ:=p.outerBill+work (N p.toOriginal)
def bill (p:Job k):ℕ:=3*p.ctx.length+2+work (N p.toOriginal)
def nleaf (p:Job k):ℕ:=p.count
def terms (p:Job k):Word:=Records.serial (List.ofFn (fun i=>(p.one i).file))
def packed (p:Job k):Word:=pair p.terms p.ctx
theorem bound (p:Job k):p.raw.length≤p.scale:=p.sourceFee.trans (Nat.le_add_right ..)
theorem context_ (k2:2≤k):Priced (scale (k:=k)) raw ctx:=
  enlarge (on_ (preserve (Original.traversal k2) Original.sourceFee) toOriginal) (fun _=>Nat.le_add_right ..)
theorem length_count (p:Job k):p.count≤p.ctx.length:=by
  change p.count≤(pair (pair (tally p.count) _) p.source).length
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
theorem count_:Numbers.N (ctx (k:=k)) nleaf:=(copy ctx).computes.first.first
theorem bill_small (k2:2≤k):Small (scale (k:=k)) bill:=by
  have ctx_:Small scale (fun p:Job k=>p.ctx.length):=WorkTape.size (context_ k2) bound
  have time_:Small scale (fun p:Job k=>work (N p.toOriginal)):=(Small.same _).of_le (fun _=>Nat.le_add_left ..)
  exact (((Small.const _ 3).mul ctx_).add (Small.const _ 2)).add time_
abbrev At (k:ℕ):=Item (nleaf (k:=k))
def src:=key (ctx (k:=k)) (n:=nleaf)
def actual (z:At k):Large:=z.1.large z.2
def single (z:At k):Leaf k:=z.1.leaf z.2
theorem old:Computes (src (k:=k)) (ctx∘Sigma.fst):=(copy src).computes.first
theorem ordinal_:Numbers.N (src (k:=k)) (fun z=>z.2.val):=(copy src).computes.second
theorem query_size (z:At k):(src z).length≤bill z.1:=by
  have c:=z.1.length_count;have i:=z.2.isLt;change z.2.val<z.1.count at i
  change (pair _ (tally z.2.val)).length≤3*z.1.ctx.length+2+_
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
theorem mask_:Computes (src (k:=k)) (fun z=>SparseBits.form k (z.1.F z.2).val):=by
  let xs:=fun z:At k=>z.1.masks.map (fun F=>SparseBits.form k F.val)
  let i:=fun z:At k=>(⟨z.2.val,by simpa only [xs,List.length_map,Original.count,nleaf] using z.2.isLt⟩:Fin (xs z).length)
  apply (Records.get_ src xs i old.first.second ordinal_).congr;intro z;simp only [i,xs,List.getElem_map];rfl
theorem leafFile:Computes (src (k:=k)) (Leaf.file∘single):=by
  let f:=fun z:At k=>z.1.toOriginal
  have input_:Computes src (Original.source∘f):=old.second
  have n:=input_.then_ (Original.nv.reindex f)
  have marks:Computes src (fun z:At k=>List.ofFn z.1.input.marked):=input_.second.second
  obtain ⟨_,lim,_⟩:=SparseSchedule.parameters k Original.nv (fun p:Original k=>p.positive) (fun p=>p.logarithm)
  have row:=plus (mul (input_.then_ (lim.reindex f)) n) (const src 1)
  exact n.both (row.both (mask_.both marks))
theorem leafSource:Computes (src (k:=k)) (Large.source∘actual):=by
  have base:=leafFile.then_ (Leaf.prepared.reindex (single (k:=k)))
  have phi:=base.then_ (CnfSource.Input.physicalFile.reindex (Leaf.cnf∘single))
  apply phi.congr;intro z;exact congrArg Formula.file (z.1.underlying z.2).symm
theorem largeExpression:Priced Large.scale Large.source (fun p=>p.leaf.term_.file):=by
  have term_:Priced MarkedIncidence.Source.bill MarkedIncidence.Source.input (fun p=>p.term_.file):=
    read_after MarkedIncidence.Source.plan MarkedIncidence.Source.pay (copy MarkedIncidence.Source.frame).computes.first
  exact after (accounted Large.header (fun _=>Nat.le_add_right ..)) (rescale Large.bill (on_ term_ Large.leaf))
theorem item:Priced (bill (k:=k)∘Sigma.fst) src (fun z=>Records.box (z.1.one z.2).file):=by
  have start:Small (bill∘Sigma.fst) (fun z:At k=>(src z).length):=(Small.same _).of_le query_size
  have physical:=start.written (totalize (leafSource (k:=k)))
  have time_:Small (bill∘Sigma.fst) (fun z:At k=>work (N z.1.toOriginal)):=(Small.same _).of_le (fun _=>Nat.le_add_left ..)
  have fit:Small (bill∘Sigma.fst) (Large.scale∘actual (k:=k)):=physical.add time_
  have unit:=after (accounted leafSource query_size) (rescale fit (on_ largeExpression actual))
  exact read_after unit query_size (Records.box_ (copy (fun z:At k=>(z.1.one z.2).file)).computes)
theorem table_:Priced (bill (k:=k)) ctx terms:=by
  have size (p:Job k):p.ctx.length+p.nleaf≤p.bill:=by have h:=p.length_count;unfold nleaf bill;omega
  have bat:=WorkTape.batch bill (ctx (k:=k)) nleaf (fun p i=>Records.box (p.one i).file) (fun p=>p.count_pos) size item
  have same (p:Job k):(List.ofFn (fun i=>Records.box (p.one i).file)).flatten=p.terms:=by
    simp only [terms,Records.serial,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have init_:Priced bill (ctx (k:=k)) (fun p=>pair p.ctx (tally p.nleaf)):=accounted ((copy ctx).computes.both count_) (fun p=>(Nat.le_add_right ..).trans (size p))
  obtain ⟨D,o,A,e,go⟩:=after init_ bat;refine ⟨D,o,A,e,?_⟩;intro p;rw [←same p];exact go p
theorem batch (k2:2≤k):Priced (scale (k:=k)) raw packed:=by
  have save:=preserve (table_ (k:=k)) (fun p=>by change p.ctx.length≤3*p.ctx.length+2+_;omega)
  exact after (context_ k2) (rescale (bill_small k2) save)
end Paper7.MainUniform.SparseJet.Job
#print axioms Paper7.MainUniform.SparseJet.Job.batch
