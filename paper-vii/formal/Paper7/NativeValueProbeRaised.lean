import Paper7.NativeValueFullSample
import Paper7.NativeDfsHistoryHermite

/-! An original full probe reads the parent tensors at its own
precision. Changing the read precision preserves the edge graph,
the immutable origin directory and every integral tensor. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeRaised
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints PermissionModulusLift.lifted
set_option maxHeartbeats 600000
def frame (a:Leaf) (w:ℕ):Rooted:=
  ⟨{a.n with p:=w},a.r.rootV,a.r.rootE,a.r.width⟩
def archive (a:Leaf) (w:ℕ):Trace a.h.g (frame a w).node:=
  ⟨a.hist.site,a.hist.media,a.hist.depthBound,a.hist.atVertex⟩
theorem consistent (a:Leaf) {w:ℕ} (rise:a.n.p≤w):Consistent a.h.g (frame a w).node (archive a w) where
  data j reach:=let h:=a.ok.data j reach; ⟨h.scale,h.ell,h.width,h.precision.trans rise⟩
  arity:=a.ok.arity
def leaf (a:Leaf) (w:ℕ) (rise:a.n.p≤w):Leaf:=⟨a.h,frame a w,archive a w,consistent a rise⟩
theorem original (a:Leaf) (w:ℕ) (rise:a.n.p≤w) (i:a.vertex) (bits:Files.Word):
    (leaf a w rise).entry i bits=a.entry i bits:=rfl

abbrev At:=ModeSample.At
def atPoint (v:At):Leaf:=leaf v.level.before (v.level.w v.t) (Nat.le_add_right ..)
theorem entry (v:At) (i:v.level.before.vertex) (bits:Files.Word):
    (atPoint v).entry i bits=v.level.before.entry i bits:=rfl

theorem parent:Prints ModeSample.raw (fun v=>(v.level.z).file):=(copy ModeSample.raw).first.second.first
theorem npoint:Prints ModeSample.raw (fun v=>(v.level.q v.t).node.file):=(copy ModeSample.raw).first.second
theorem field_ (j:Fin 9):Prints ModeSample.raw (fun v=>tally (v.level.z.fields j)):=
  parent.then_ ((NativeDfsActive.field j).reindex (fun v:At=>v.level.z))
theorem width:Prints ModeSample.raw (fun v=>tally (v.level.w v.t)):=
  npoint.then_ ((NodePoint.field 7).reindex (fun v:At=>(v.level.q v.t).node))
theorem source:Prints ModeSample.raw (fun v=>(atPoint v).r.source):=by
  let get:=field_
  have head_:Prints ModeSample.raw (fun v=>tuple (atPoint v).n.fields):=tupleNine ModeSample.raw
    (fun v=>v.level.s.E) (fun v=>v.level.s.V) (fun v=>v.level.s.H) (fun v=>v.level.s.scale)
    (fun v=>v.level.s.delta) (fun v=>v.level.s.depth) (fun v=>v.level.w v.t) (fun v=>v.level.z.ell)
    (fun v=>v.level.z.B) (get 0) (get 1) (get 2) (get 3) (get 4) (get 5) width (get 7) (get 8)
  exact (copy ModeSample.raw).first.first.both (head_.both parent.second)

theorem leaf_file:Prints ModeSample.raw (fun v=>(atPoint v).r.leaf.source):=
  source.then_ (Rooted.sourceFile.reindex (fun v:At=>(atPoint v).r))
end Paper7.NativeValueOracle.ProbeRaised
#print axioms Paper7.NativeValueOracle.ProbeRaised.original
#print axioms Paper7.NativeValueOracle.ProbeRaised.leaf_file
