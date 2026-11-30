import Paper7.PrecisionTransportReachedNode
import Paper7.NativeDfsLagrangeOriginal

/-! Immediately after a complete widened probe, generate its original
Lagrange request from the reached parent and computed width. The only
numerical payload consists of these full probe words. The output gives
all retained Taylor coordinates for arbitrary widened ordinates. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original.WideProbe
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
  NativeDfsLagrange NativeDfsLagrange.Original NativeFinite FinitePrecision NativeBinary PermissionJetRingRegisters
  PermissionModulusSchedule WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
abbrev Point:=PublicLagrange.At
abbrev width (p:Point) (w:ℕ):=p.1.frozen.work (p.1.z.p-1) w p.2
structure Job where
  point:Point
  parent:ℕ
  value:ℕ→AlgebraWord point.1.f (width point parent) point.1.z.ell
abbrev Job.b (j:Job):=j.point.1
abbrev Job.ord (j:Job):=Orders j.point
abbrev Job.N (j:Job):=PublicLagrange.N j.point
abbrev Job.W (j:Job):=width j.point j.parent
def src (j:Job):Files.Word:=Files.pair (childSource (j.point,j.parent))
  (samples j.b.s.scale j.W j.b.z.ell j.N j.value)
def out (j:Job):Files.Word:=
  let f:=j.b.f;let n:=degree j.b.s.scale
  let P:=NativeProbes.interpolate (fun i:Fin j.N=>NativeDfsProbe.node f n j.W j.b.z.ell i.val) (fun i=>j.value i.val)
  vectors j.W j.b.z.ell n j.ord (fun i=>array f j.b.hm j.b.deg (P.coeff i))
theorem retained:Prints src out:=by
  let c:=copy src;let pair_:=fun j:Job=>(j.point,j.parent)
  let par:=fun j:Job=>j.b.z;let at_:=fun j:Job=>j.point
  have graph:Prints src (Parent.file∘par):=c.first.first.second.first
  let ns:=fun j:Job=>params j.b.s.scale j.W j.b.z.ell j.N j.ord
  have fields (i:Fin 5):Prints src (fun j=>tally (ns j i)):=by
    fin_cases i
    · exact graph.then_ ((NativeDfsActive.field 3).reindex par)
    · exact c.first.then_ (child_width.reindex pair_)
    · exact graph.then_ ((NativeDfsActive.field 7).reindex par)
    · exact c.first.first.then_ (PublicLagrange.count_.reindex at_)
    · exact c.first.first.then_ (orders.reindex at_)
  have packet:=Files.frame src (by decide:5≤252) ns _ fields c.second
  obtain ⟨D,o,f,C,d,clk,interp⟩:=NativeDfsLagrange.Original.original
  apply packet.raw clk;intro j
  have positive:0<j.W:=by
    rw [show j.W=max (j.b.w j.point.2) (budget j.b.s.a j.b.z.u j.b.s.E+j.parent) from frozen_width ..]
    exact (Nat.add_pos_left j.b.mesh.parent.ppos _).trans_le (le_max_left _ _)
  exact interp j.b.s.scale j.W j.b.z.ell j.N j.ord positive j.b.mesh.jet (Nat.add_pos_left (by decide:0<1) _)
    (j.b.capacity j.point.2) j.value
end Paper7.NativeRow.PublicFile.Original.WideProbe
#print axioms Paper7.NativeRow.PublicFile.Original.WideProbe.retained
