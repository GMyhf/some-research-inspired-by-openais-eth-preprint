import Paper7.NormalBarrierBinaryPathOriginal
import Paper7.NormalBarrierBinaryPathHalfValues
/-! The state-block file starts with the numbered native graph and its
compact incident word. Extract just the real copy positions and the two
neighboring bundles, then call the stored-modulus multiplication reader. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.GatePorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle NativeDfsLeaf
open BitPath StatePath LiteralBasis WordClass.Physical Geometry
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
structure Query where
  x:Experiment
  j:Fin (Blocks x.a)
  σ:Fin (Links x.a*2)→Bool
def Query.v (p:Query):Vertex p.x.a:=BitPath.gate p.j
def Query.spin (p:Query):LocalSpin.Query:=⟨p.x.graph,(vertex p.x.a p.v).val,p.σ⟩
def Query.raw (p:Query):=p.spin.key false
def Query.y (p:Query):Wire p.x.a→Bool:=Geometry.reading p.x.job p.v p.σ
def Query.job (p:Query):Directory.BlockAt where
  seedFile:=p.x.kit
  prior:=p.x.job.input
  i:=p.j
  bits_:=fun i=>p.y (BitPath.copy i)
  x:=BitPath.state p.y p.j.castSucc
  y:=BitPath.state p.y p.j.succ
theorem context_:Prints Query.raw (fun q=>q.x.job.input):=(copy Query.raw).first.second.second.first
theorem cache:Prints Query.raw (fun p=>p.job.descriptor):=(copy Query.raw).first.second.second
theorem width_:Num Query.raw (fun p=>Width p.x.a):=context_.then_ (Geometry.bits.reindex (fun p:Query=>p.x.job))
theorem length_:Num Query.raw (fun p=>p.x.a.width):=context_.then_ (marks.reindex (fun p:Query=>p.x.job))
theorem edges_:Num Query.raw (fun p=>p.x.a.graph.E):=context_.then_ (oldE.reindex (fun p:Query=>p.x.job))
theorem groupId:Num Query.raw (fun p=>p.j.val):=by
  let base:=(context_.then_ (oldRows.reindex (fun p:Query=>p.x.job))).tallyAdd length_
  apply (subNum (copy Query.raw).second.first base).congr;intro p;apply congrArg tally
  change (p.x.a.graph.V+p.x.a.graph.H+(p.x.a.width+p.j.val))-
    (p.x.a.graph.V+p.x.a.graph.H+p.x.a.width)=p.j.val
  omega
theorem groupSize:Num Query.raw (fun p=>arity p.j):=by
  have first:=ChoiceGrid.multiply groupId width_
  have remain:=subNum length_ first
  have choose:=MaskFile.choose (ChoiceGrid.compare width_ remain) width_ remain
  apply choose.congr;intro p
  by_cases h:Width p.x.a≤p.x.a.width-p.j.val*Width p.x.a <;>simp [arity,BinaryPath.first,h,min_def]
abbrev Kind (n:Query→ℕ):=At n
theorem halfNum {A:Type} {src:A→Word} {p:A→Geometry.Job} {e:(x:A)→Wire (p x).a} (side:Bool)
    (val:Num src (fun x=>(wire (p x).a (e x)).val)):
    Num src (fun x=>(half (p x).a (e x,side)).val):=by
  cases side with
  | false=>exact (constant src (tally 0)).tallyAdd (ChoiceGrid.multiply (constant src (tally 2)) val)
  | true=>exact (constant src (tally 1)).tallyAdd (ChoiceGrid.multiply (constant src (tally 2)) val)
theorem slice {A:Type} {src:A→Word} (q:A→Query) (raw:Prints src (Query.raw∘q)) (edge:(z:A)→Wire (q z).x.a) (side:Bool)
    (number:Num src (fun z=>(wire (q z).x.a (edge z)).val))
    (at_:∀z,BitPath.endpoint (q z).x.q.host (edge z) side=(q z).v):
    Flag src (fun z=>(q z).y (edge z)):=by
  let p:=fun z=>(q z).x.job
  let which:=fun z=>half (p z).a (edge z,side)
  have yes (z:A):((q z).spin).keep false (which z)=true:=by
    change decide ((vertex (p z).a (q z).v).val=((p z).left (half (p z).a (edge z,side))).val)=true
    rw [Job.left,Equiv.symm_apply_apply]
    exact decide_eq_true (congrArg (fun v=>(vertex (p z).a v).val) (at_ z).symm)
  apply (LocalSpin.port false (Query.spin∘q) which raw (halfNum (p:=p) (e:=edge) side number) yes).congr
  intro z;exact congrArg List.singleton (port_bit (p z) (q z).v (q z).σ (edge z) side (at_ z)).symm
abbrev Slot:=At (fun q:Query=>arity q.j)
def slotInput:=indexed Query.raw (fun q=>arity q.j)
theorem copies:Prints Query.raw (fun q=>q.job.job.localBits):=by
  have root:Prints slotInput (Query.raw∘Sigma.fst):=(copy slotInput).first
  have i:Num slotInput (fun q=>(member q.1.j q.2).val):=
    (ChoiceGrid.multiply (root.then_ (groupId.reindex Sigma.fst)) (root.then_ (width_.reindex Sigma.fst))).tallyAdd (copy slotInput).second
  have e:=root.then_ (edges_.reindex Sigma.fst);have w:=root.then_ (length_.reindex Sigma.fst)
  have bit_:=slice Sigma.fst root (fun q:Slot=>BitPath.copy (member q.1.j q.2)) true
    (e.tallyAdd (w.tallyAdd i)) (fun q=>congrArg BitPath.gate (same_block (bundle_pos _) q.1.j q.2))
  exact vector Query.raw _ _ groupSize bit_
abbrev StatePort:=At (fun q:Query=>Width q.x.a)
def stateInput:=indexed Query.raw (fun q=>Width q.x.a)
theorem bundle (after:Bool):Prints Query.raw (fun q=>List.ofFn (if after then q.job.y else q.job.x)):=by
  let raw:=copy stateInput
  have root:Prints stateInput (Query.raw∘Sigma.fst):=raw.first
  have e:=root.then_ (edges_.reindex Sigma.fst);have w:=root.then_ (length_.reindex Sigma.fst)
  have b:=root.then_ (width_.reindex Sigma.fst);have j:=root.then_ (groupId.reindex Sigma.fst)
  cases after with
  | false=>
    have number:=e.tallyAdd (w.tallyAdd (w.tallyAdd (raw.second.tallyAdd (ChoiceGrid.multiply b j))))
    have each:=slice Sigma.fst root (fun q:StatePort=>BitPath.bundle q.1.j.castSucc q.2) true number (fun q=>after_cast q.1.j)
    exact vector Query.raw _ _ width_ each
  | true=>
    have number:=e.tallyAdd (w.tallyAdd (w.tallyAdd (raw.second.tallyAdd (ChoiceGrid.multiply b j.successor))))
    have each:=slice Sigma.fst root (fun q:StatePort=>BitPath.bundle q.1.j.succ q.2) false number (fun q=>before_succ q.1.j)
    exact vector Query.raw _ _ width_ each
theorem ordinary:Prints Query.raw (fun p=>[QuadraticVerifier.RankReduction.Tape.bit
    (StatePath.entry (B p.x.a.width) (enough_states p.x.a.width)
      (multiplier p.x.kit.seed.1 p.job.bits_ p.j) p.job.x p.job.y)]):=by
  have key:Prints Query.raw (Directory.BlockAt.key∘Query.job):=
    cache.both (groupId.both (copies.both ((bundle false).both (bundle true))))
  exact key.then_ (Directory.BlockAt.entry.reindex Query.job)
theorem original_bit:Prints Query.raw (fun p=>[QuadraticVerifier.RankReduction.Tape.bit
    (p.x.job.net.lval (vertex p.x.a p.v) p.σ)]):=by
  apply ordinary.congr;intro p
  have table_:=row_reply p.x.q.host p.x.kit.seed (.inr (.inl p.j)) (localBits p.x.job p.v p.σ)
  have physical:=congrArg List.singleton (nativeRow p.x.job p.v p.σ)
  exact table_.trans physical.symm
end Paper7.NormalBarrier.BinaryPath.GatePorts
#print axioms Paper7.NormalBarrier.BinaryPath.GatePorts.ordinary
