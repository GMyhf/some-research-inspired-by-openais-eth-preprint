import Paper7.DensePackedRequest

/-! From the original dense input bytes and the printed packet/slot
geometry to all the completed probes and retained jet words of a node.
The running time has a single 2^L factor and work space is polynomial. -/
noncomputable section
namespace Paper7.DenseCreation.Packed
open DensePacketRing NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open MainUniform MainUniform.Numbers MainUniform.SumDispatch FinitePrecision
open NativePackets NativeDfsLagrange.Original NativeDfsActive.Probe
open scoped BigOperators
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

theorem prepare_family : Computes (key archive (n:=N)) (fun z => (z.1.family z.2).source) := by
  let first := key archive (n:=N)
  let count_ := fun z : Item N => z.1.B
  let sub := key first (n:=count_)
  let pack := fun z : Item count_ => z.1.1.loc z.1.2 z.2
  have node_ := SumDispatch.source archive N
  have j_ := SumDispatch.ordinal archive N
  have get (i : Fin 8) := node_.then_ ((field_ i).reindex Sigma.fst)
  have arc : Computes archive (fun u => pair u.L.archive u.R.archive) := (copy archive).computes.second
  have weights_ := node_.then_ (arc.reindex Sigma.fst)
  have localHdr := (get 0).both ((get 1).both ((const first 1).both (j_.both (constant first []).computes)))
  have params_ := (get 2).both ((get 3).both (constant first []).computes)
  have old := SumDispatch.source first count_
  have geo_ : Computes archive record := (copy archive).computes.first.second
  have public_ := old.then_ ((node_.then_ (geo_.reindex Sigma.fst)).reindex Sigma.fst)
  have selected := ClausePrefix.Raw.getFin (fun z : Item count_ => fun k => (z.1.1.geom k).file) Sigma.snd public_ (SumDispatch.ordinal first count_)
  have ctx : Computes sub (Local.file ∘ pack) := (old.then_ (localHdr.reindex Sigma.fst)).both
    ((old.then_ (params_.reindex Sigma.fst)).both (selected.both (old.then_ (weights_.reindex Sigma.fst))))
  have actual := ctx.then_ (Local.prepared.reindex pack)
  have reqs := Records.table first count_ (fun z k => (z.1.loc z.2 k).packet.input.source) (get 5) actual
  have one_ := node_.then_ (dummy_file.reindex Sigma.fst)
  have bank_ : Computes first (fun z : Item N => Records.serial (List.ofFn (z.1.family z.2).inputs)) := by
    apply (one_.both reqs).congr
    intro z
    rw [List.ofFn_succ,Records.cons]
    rfl
  have cnt := plus (get 5) (const first 1)
  have head_ := (constant first []).computes.both ((get 0).both ((get 1).both ((const first 1).both (cnt.both (constant first []).computes))))
  exact (head_.both bank_).both cnt

theorem prepare_node : Computes archive (fun u => u.node.source) := by
  have c := Records.table archive N (fun u j => (u.family j).source) n_file prepare_family
  have head_ := (field_ 0).both ((field_ 1).both ((const archive 1).both (n_file.both ((field_ 4).both (constant archive []).computes))))
  exact (head_.both c).both n_file

theorem samples_ordinary : Timed raw (fun u => u.node.data) (fun u => 2^(2^u.a)+1) := by
  exact Timed.pre (NativeValueOracle.Capped.totalize (acquire.then_ prepare_node))
    (Node.sampled.reindex node) (fun _ => Nat.zero_lt_succ _)

theorem jets_ordinary : Timed raw (fun u => u.node.jets) (fun u => 2^(2^u.a)+1) := by
  exact Timed.pre (NativeValueOracle.Capped.totalize (acquire.then_ prepare_node))
    (Node.ordinary.reindex node) (fun _ => Nat.zero_lt_succ _)

def Original (u : Packed) := (∀v,CreatedFactors.Valid u.b (u.L.tables u.rows v)) ∧
  (∀v,CreatedFactors.Valid u.b (u.R.tables u.cols v))
def Live (u : Packed) := (∀v,0<Fintype.card (ProductContraction.Ports (u.L.owner u.rows) v)) ∧
  (∀v,0<Fintype.card (ProductContraction.Ports (u.R.owner u.cols) v))

def sourcePoly (u : Packed) := RootProbes.localPolynomial u.G (u.L.owner u.rows) (u.R.owner u.cols)
  (u.L.tables u.rows) (u.R.tables u.cols) (Element u.s u.w 1) u.t

theorem value_eq (u : Packed) (ok : u.Original) (j : Fin u.N) :
    u.node.value j = RootProbes.getProbe u.G (u.L.owner u.rows) (u.R.owner u.cols)
      (u.L.tables u.rows) (u.R.tables u.cols) (Element u.s u.w 1) u.b u.t (u.node.points j) := by
  let R := Element u.s u.w 1
  let r := fun k (i : Fin (u.G.rows k)) (h : Bool) => (u.L.unary (u.rows ⟨k,i⟩) (SideInput.bit h) : R)
  let c := fun k (i : Fin (u.G.cols k)) (h : Bool) => (u.R.unary (u.cols ⟨k,i⟩) (SideInput.bit h) : R)
  let K := weights u.G u.t (u.node.points j)
  change (∏ k,(sample u.G r c K (u.factor:R)).values k)=_
  rw [sample_value]
  have er : r=RootProbes.rowData u.G (u.L.owner u.rows) (u.L.tables u.rows) R u.b := by
    funext k i h;exact congrArg (fun z : ℤ => (z:R)) (u.L.marginal_eq u.rows ⟨k,i⟩ h).symm
  have ec : c=RootProbes.colData u.G (u.R.owner u.cols) (u.R.tables u.cols) R u.b := by
    funext k i h;exact congrArg (fun z : ℤ => (z:R)) (u.R.marginal_eq u.cols ⟨k,i⟩ h).symm
  change _=(_*_)*small u.G _ _ _
  rw [er,ec,factor,Int.cast_mul,u.L.scalar_eq u.rows _ _ ok.1,u.R.scalar_eq u.cols _ _ ok.2]
  rfl

theorem actual_jets (u : Packed) (ok : u.Original) (live : u.Live) :
    u.node.jets = samples u.s u.w 1 u.d (fun j => u.sourcePoly.coeff j) := by
  let real_ := OriginalNode.original u.G (u.L.owner u.rows) (u.R.owner u.cols) (u.L.tables u.rows) (u.R.tables u.cols)
    u.s u.w u.b u.d u.t u.prec u.room
  have same : u.node.value=real_.value := by
    funext j
    exact (value_eq u ok j).trans (OriginalNode.original_value u.G _ _ _ _ u.s u.w u.b u.d u.t u.prec u.room j).symm
  have out := OriginalNode.jet_file u.G _ _ _ _ u.s u.w u.b u.d u.t u.prec u.room ok.1 ok.2 live.1 live.2
  apply Eq.trans _ out
  change u.node.jets=real_.jets
  unfold Node.jets Node.polynomial
  rw [same]
  rfl

end Paper7.DenseCreation.Packed
#print axioms Paper7.DenseCreation.Packed.jets_ordinary
#print axioms Paper7.DenseCreation.Packed.actual_jets
