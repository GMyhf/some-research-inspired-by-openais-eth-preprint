import Paper7.DenseCheckerboardBudget
import Paper7.MainUniformClauseRawFile
import Paper7.MainUniformSumDispatch

/-! A single multi-tape machine reads one explicit checkerboard and a
length-framed list of specified original addresses. It prints every
requested child word, including repetitions and an empty batch. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open Physical NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage
open DenseCreation MainUniform MainUniform.Numbers MainUniform.SumDispatch
open Filter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators
namespace GridInput
structure Domain (C U:ℕ) where
  data:GridInput
  late:U≤data.w
  pcap:data.p≤C*(scale data.w+1)
  valid:data.valid
abbrev Item_ (C U:ℕ):=(z:Domain C U)×Request z.data
def task {C U:ℕ} (x:Item_ C U):Task:=⟨x.1.data,x.2⟩
def result {C U:ℕ} (x:Item_ C U):=let q:=address (task x)
  NativeDfsLeaf.RingFiles.block q.S q.w 1 (q.ν (NativeNetwork.contraction (charts (task x)).nativeNet))
abbrev limit (C U:ℕ):Prop:=∀w,U≤w→2^(packetWidth w*((C+92)*((scale w).log2+1)))≤2^(2*w)
theorem cutoff (C:ℕ):∃U,limit C U:=eventually_atTop.mp (base_exponent C)
theorem raw {C U:ℕ} (later:limit C U):Computes (file∘Domain.data (C:=C) (U:=U))
    (fun x=>Root.stream Root.probesAt x.data.root):=by
  apply timed_poly (probes.reindex Domain.data);intro x
  let z:=x.data
  have room:0<(C+92)*((scale z.w).log2+1):=by positivity
  have exp:packetWidth z.w≤packetWidth z.w*((C+92)*((scale z.w).log2+1)):=Nat.le_mul_of_pos_right _ room
  exact Nat.add_le_add_right ((Nat.pow_le_pow_right (by decide:0<2) exp).trans ((later _ x.late).trans z.contains)) 1
theorem each {C U:ℕ} (later:limit C U):Computes (requestFile∘(task (C:=C) (U:=U))) result:=by
  have execute:=timed_poly (child.reindex (task (C:=C) (U:=U))) (fun x=>by
    let q:=address (task x)
    have price:=q.price C x.1.pcap
    have bound: q.gas≤x.1.data.file.length:=price.trans ((later _ x.1.late).trans x.1.data.contains)
    change q.gas≤(pair x.1.data.file (brief x.1.data x.2)).length+1
    rw [NativeDfsLeaf.Product.pair_size];omega)
  exact execute.congr (fun x=>child_value (task x) x.1.valid)
structure Batch (C U:ℕ) where
  base:Domain C U
  size_:ℕ
  chosen:Fin size_→Request base.data
namespace Batch
variable {C U:ℕ}
def request (x:Batch C U) (i:Fin x.size_):Item_ C U:=⟨x.base,x.chosen i⟩
def names (x:Batch C U):=Records.serial (List.ofFn (fun j=>brief x.base.data (x.chosen j)))
def source (x:Batch C U):=pair x.base.data.file (pair (tally x.size_) x.names)
def output (x:Batch C U):=Records.serial (List.ofFn (fun j=>result (x.request j)))
theorem machine (later:limit C U):Computes (source (C:=C) (U:=U)) output:=by
  let src:=@source C U;let n:=Batch.size_ (C:=C) (U:=U)
  have file_:Computes src (fun x=>x.base.data.file):=(copy src).computes.first
  have get:=SumDispatch.source src n
  have ord:=SumDispatch.ordinal src n
  have lists:=get.then_ ((copy src).computes.second.second.reindex Sigma.fst)
  have query:=ClausePrefix.Raw.getFin (fun (x:SumDispatch.Item n) j=>brief x.1.base.data (x.1.chosen j)) Sigma.snd lists ord
  have raw_:= (get.then_ (file_.reindex Sigma.fst)).both query
  have values:=raw_.then_ ((each later).reindex (fun x:SumDispatch.Item n=>x.1.request x.2))
  exact Records.table src n (fun x j=>result (x.request j)) (copy src).computes.second.first values
end Batch
end GridInput
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.each
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.Batch.machine
