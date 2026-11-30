import Paper7.DenseCheckerboardPromise
import Paper7.DenseMeshSamples

/-! The checkerboard input's indexed tables retain their creation
promise at every actual packed node. The entire output stream
contains original indexed completed probes and their original jets. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open Physical FinitePrecision DenseCreation NativeDfsControl NativeDfsControl.Files
open ProductContraction CreatedFactors NativeDfsLeaf.RingFiles DensePacketRing
open scoped BigOperators
variable {E:Type} [Fintype E] [DecidableEq E] (s:SideInput) (p:E≃Fin s.m) (v:Fin s.side.vertices)
omit [Fintype E] [DecidableEq E] in
theorem reindex_table:
    s.tables p v=fun x=>s.tables (Equiv.refl _) v (fun j=>x ((s.fiber p v).symm j)):=by
  funext x
  change ((s.side.tables v (s.colorings p v x):ℤ):Word s.p)=_
  apply congrArg ((↑):ℤ→Word s.p)
  apply congrArg (s.side.tables v);funext j;rfl
theorem reindex_valid (given:Valid s.b (s.tables (Equiv.refl _) v)):Valid s.b (s.tables p v):=by
  rw [reindex_table];exact renamed (s.fiber p v) _ given
omit [DecidableEq E] in
theorem reindex_live (given:0<Fintype.card (Ports s.side.owner v)):
    0<Fintype.card (Ports (s.owner p) v):=by rw [Fintype.card_congr (s.fiber p v)];exact given
namespace GridInput
theorem actual (z:GridInput) (ok:z.valid) (t:z.root.parent.points):
    let v:=z.root.point t
    (∀j,v.request.node.value j=RootProbes.getProbe v.F.G (v.request.L.owner v.F.old) (v.request.R.owner v.F.old)
      (v.request.L.tables v.F.old) (v.request.R.tables v.F.old) (Element v.z.scale (v.q.sheet 7) 1)
      v.b v.q.point.val (v.request.node.points j)) ∧
    v.request.node.jets=NativeDfsLagrange.Original.samples v.z.scale (v.q.sheet 7) 1 (v.q.sheet 6) (fun j=>v.request.sourcePoly.coeff j):=by
  let v:=z.root.point t
  have h:=z.promises ok
  apply v.completed
  · exact ⟨fun i=>reindex_valid z.L v.F.old i (h.1 i),fun i=>reindex_valid z.R v.F.old i (h.2.2.1 i)⟩
  · exact ⟨fun i=>reindex_live z.L v.F.old i (h.2.1 i),fun i=>reindex_live z.R v.F.old i (h.2.2.2 i)⟩
theorem jet_machine:DensePacketRing.Timed file ((Root.stream Root.jetsAt)∘root) (Root.gas∘root):=
  DensePacketRing.Timed.pre (NativeValueOracle.Capped.totalize boot) (Root.all_jets.reindex root)
    (fun _=>Nat.succ_pos _)
end GridInput
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.actual
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.jet_machine
