import Paper7.NormalBarrierBinaryPathOriginal
import Paper7.NormalBarrierBinaryPathLocalSpin
import Paper7.NormalBarrierOriginalRequest

/-! The real historical leaf request contains just the cached descriptor,
one combined binary vertex name, and a compact port word. Recover the
numbered topology from that descriptor and decode the proper side ID. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Geometry WordClass.Physical
attribute [local irreducible] Prints Computes
structure Visit where
  x:Experiment
  i:Fin (x.graph.V+x.graph.H)
  σ:Fin x.graph.E→Bool
def Visit.q (v:Visit):OwnerFile.Query:=⟨v.x.graph.start.geom,v.σ,v.i⟩
def Visit.raw (v:Visit):=OriginalRequest.source v.x.graph v.i v.q.ports
theorem descriptor:Prints Visit.raw (fun a=>a.x.directory):=(copy Visit.raw).first
theorem layout:Prints Visit.raw (fun a=>a.x.graph.source):=
  Geometry.originalFile (fun a:Visit=>a.x.job) (fun a=>a.x.directory) descriptor.first descriptor
theorem countV:Num Visit.raw (fun v=>v.x.graph.V):=descriptor.first.then_ (vertexCount.reindex (fun v:Visit=>v.x.job))
theorem countH:Num Visit.raw (fun v=>v.x.graph.H):=descriptor.first.then_ (linkCount.reindex (fun v:Visit=>v.x.job))
theorem idNum:Num Visit.raw (fun v=>v.i.val):=by
  let bound:=fun v:Visit=>v.x.graph.V+v.x.graph.H
  let fld:=fun v:Visit=>CircuitEncoding.Code.field v.x.graph.width v.i.val
  have spell (v:Visit):BinaryIndex.value (fld v)=v.i.val:=
    BinaryIndex.field_val _ _ (OriginalRequest.fits v.x.graph v.i)
  have f:Prints Visit.raw fld:=(copy Visit.raw).second.first
  apply (CNFPad.bounded_number Visit.raw fld bound f (countV.tallyAdd countH) (fun v=>by rw [spell];exact v.i.isLt.le)).congr
  intro v;exact congrArg tally (spell v)
structure Left where
  x:Experiment
  v:Fin x.graph.V
  σ:Fin x.graph.E→Bool
def Left.visit (a:Left):Visit:=⟨a.x,Fin.castAdd a.x.graph.H a.v,a.σ⟩
def Left.spin (a:Left):LocalSpin.Query:=⟨a.x.graph,a.v.val,a.σ⟩
theorem Left.ports (a:Left):a.visit.q.ports=a.spin.word false:=by
  have left:a.visit.q.left=true:=decide_eq_true a.v.isLt
  change a.visit.q.spin (!a.visit.q.left)=_
  rw [left];rfl
theorem Left.key:Prints (Visit.raw ∘ Left.visit) (LocalSpin.Query.key false ∘ Left.spin):=by
  let src:=Visit.raw ∘ Left.visit
  have spin:Prints src (fun a=>a.spin.word false):=(copy src).second.second.congr Left.ports
  exact (layout.reindex Left.visit).both ((idNum.reindex Left.visit).both spin)
structure Right where
  x:Experiment
  v:Fin x.graph.H
  σ:Fin x.graph.E→Bool
def Right.visit (a:Right):Visit:=⟨a.x,Fin.natAdd a.x.graph.V a.v,a.σ⟩
def Right.spin (a:Right):LocalSpin.Query:=⟨a.x.graph,a.v.val,a.σ⟩
theorem Right.ports (a:Right):a.visit.q.ports=a.spin.word true:=by
  have right:a.visit.q.left=false:=by apply decide_eq_false;change ¬a.x.graph.V+a.v.val<a.x.graph.V;omega
  change a.visit.q.spin (!a.visit.q.left)=_
  rw [right];unfold OwnerFile.Query.spin OwnerFile.Query.localID
  change selected true _ _ ((a.x.graph.V+a.v.val)-a.x.graph.V) a.σ=_
  rw [Nat.add_sub_cancel_left];rfl
theorem Right.key:Prints (Visit.raw ∘ Right.visit) (LocalSpin.Query.key true ∘ Right.spin):=by
  let src:=Visit.raw ∘ Right.visit
  have spin:Prints src (fun a=>a.spin.word true):=(copy src).second.second.congr Right.ports
  have local_:Num src (fun a=>a.v.val):=by
    apply (subNum (idNum.reindex Right.visit) (countV.reindex Right.visit)).congr;intro a
    exact congrArg tally (Nat.add_sub_cancel_left a.x.graph.V a.v.val)
  exact (layout.reindex Right.visit).both (local_.both spin)

end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.Left.key
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.Right.key
