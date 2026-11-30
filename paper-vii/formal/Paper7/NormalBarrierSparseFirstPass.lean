import Paper7.NormalBarrierTruncatedTemplate
import Paper7.NormalBarrierCandidateFile
import Paper7.NormalBarrierDecodeFile
import Paper7.NormalBarrierTimedComposition

/-! A single actual sparse first pass prepares all original candidate
primes, invokes one complete original truncated root per candidate,
retains every real bucket word and returns its maximum-population row. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.SparseFirstPass
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ExtensionNetwork TruncatedNetwork OwnedTemplateFiles QuotientRecovery
attribute [local irreducible] Prints Computes

structure Input (C : ℕ) where
  host : Source
  sparsity : ℕ
  hidden : ℕ
  privateBound : ∀i,host.hidden i≤hidden
  root : History.RootBounds host.base C
def Input.source (a : Input C):Word:=pair a.host.raw (tally a.sparsity)
def Input.parameter (a : Input C):CandidateFile.Input:=⟨a.host.width,a.sparsity⟩
def Input.primes (a : Input C):=a.parameter.list
def Input.prepared (a : Input C):Word:=pair a.source (names a.primes)
def Input.n (a : Input C):=a.primes.length
def Input.gas (K : ℕ) (a : Input C):=(2^a.hidden+1)*D1Budget.rounded K a.host.graph.s a.host.graph.delta
def Input.winning (a : Input C):=BestRowFile.winning a.host.model a.sparsity

theorem prepared (C : ℕ) : Prints (Input.source (C:=C)) Input.prepared := by
  have width:Num (Input.source (C:=C)) (fun a=>a.host.width):=
    count (fun a:Input C=>OwnedTemplateFiles.Mark.file ∘ a.host.mark) (copy Input.source).first.second.second
  have args:Prints (Input.source (C:=C)) (CandidateFile.Input.source ∘ Input.parameter):=
    width.both (copy Input.source).second
  exact (copy Input.source).both (args.then_ (CandidateFile.ordinary.reindex Input.parameter))

abbrev Item (C : ℕ):=At (Input.n (C:=C))
def Item.source (C : ℕ):=indexed (Input.prepared (C:=C)) Input.n
def Item.prime (a : Item C):=(a.1.primes)[a.2]
def Item.ready (a : Item C):TruncatedNetwork.Ready C where
  trial:=⟨a.1.host,Item.prime a,(BestRowFile.candidate_allowed a.1.host.width a.1.sparsity
    (List.get_mem a.1.primes a.2)).1⟩
  hidden:=a.1.hidden
  privateBound:=a.1.privateBound
  root:=a.1.root

theorem Item.request (C : ℕ) : Prints (Item.source C) (TruncatedNetwork.Ready.source ∘ Item.ready) := by
  have prime:Num (Item.source C) Item.prime:=name_at (copy (Item.source C)).first.second Sigma.snd (copy (Item.source C)).second
  exact (copy (Item.source C)).first.first.first.both prime

def Input.bestInput (a : Input C):BestRowFile.Input:=
  ⟨BestRowFile.record a.host.model 2,(candidates a.host.width a.sparsity).map (BestRowFile.record a.host.model)⟩
def Input.row (a : Input C) (j : Fin a.n):Word:=(BestRowFile.record a.host.model (a.primes[j])).file

theorem Input.all_rows (a : Input C) :
    (List.ofFn (fun j:Fin a.n=>pair (a.row j) [])).flatten=a.bestInput.source := by
  change (List.ofFn (fun j:Fin a.primes.length=>pair ((BestRowFile.record a.host.model (a.primes[j])).file) [])).flatten=_
  have eq_:(List.ofFn (fun j:Fin a.primes.length=>pair ((BestRowFile.record a.host.model (a.primes[j])).file) []))=
      a.primes.map (fun p=>pair (BestRowFile.record a.host.model p).file []):=
    List.ofFn_getElem_eq_map (l:=a.primes) (f:=fun p=>pair (BestRowFile.record a.host.model p).file [])
  rw [eq_,←List.flatMap_def]
  rw [←DecodeFile.frames_map]
  simp only [Input.primes,Input.parameter,CandidateFile.Input.list,List.map_cons,FoldFiles.frames,Input.bestInput,BestRowFile.Input.source,List.map_map]
  rfl


theorem ordinary (C : ℕ) : ∃K,DensePacketRing.Timed (Input.source (C:=C))
    (fun a=>a.winning.file) (Input.gas K) := by
  obtain ⟨K,root⟩:=TruncatedNetwork.bucket_timed C
  have fuel (a:Input C):0<a.gas K:=Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.host.graph.s a.host.graph.delta)
  have run_:DensePacketRing.Timed (Item.source C) (fun a=>a.1.row a.2) (Input.gas K ∘ Sigma.fst):=
    DensePacketRing.Timed.pre (Item.request C) (root.reindex Item.ready) (fun a=>fuel a.1)
  have framed:=run_.after ((copy _).first.both (constant _ [])).computes (fun a=>fuel a.1)
  have cnt:Num (Input.prepared (C:=C)) Input.n:=names_length (copy Input.prepared).second
  have pos (a:Input C):0<a.n:=by change 0<(2::candidates a.host.width a.sparsity).length;simp
  have gathered:=DensePacketRing.Timed.many Input.n (fun a j=>pair (a.row j) []) cnt.computes pos fuel framed
  have all_:=gathered.congr_ Input.all_rows
  have selected:=all_.after
    ((copy _).first.then_ (BestRowFile.ordinary.reindex Input.bestInput)).computes fuel
  exact ⟨K,DensePacketRing.Timed.pre (prepared C) selected fuel⟩

end Paper7.NormalBarrier.Isolation.SparseFirstPass
#print axioms Paper7.NormalBarrier.Isolation.SparseFirstPass.ordinary
