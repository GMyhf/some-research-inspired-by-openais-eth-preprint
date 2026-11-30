import Paper7.DenseCheckerboardBank
import Paper7.DenseMeshSamples
import Paper7.NativeDfsRootFrame

/-! The object feeding the numerical E4 evaluator is the original
checkerboard incidence graph and the two immutable explicit numerical
banks. Its root directory is generated from the numbered graph. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open FinitePrecision DenseCreation NativeDfsControl NativeDfsControl.Files NativeDfsActive
open NativeDfsNetwork.PacketPorts NativePhysicalSlots MainUniform MainUniform.Numbers
open ProductContraction DenseBinarySource Physical Filter
open scoped BigOperators Classical
def good (w:ℕ):Prop:=0<w ∧ 0<gridSide w ∧ 131072≤(scale w/(4*w)).log2 ∧
  NativePrinted.leafThreshold (scale w) (scale w/(4*w)).log2<M (gridSide w) w ∧
  (2^NativePrinted.exponent (scale w/(4*w)).log2 0)^1000≤scale w
theorem eventually_good:∀ᶠ w:ℕ in atTop,good w:=by
  filter_upwards [parameters,active_root,printed_size 131072,eventually_ge_atTop 1] with w h a l p
  exact ⟨p,h.1,l,a.2⟩
structure GridInput where
  w:ℕ
  p:ℕ
  b:ℕ
  pp:0<p
  live:good w
  T:Keys (gridSide w) w→Word p
namespace GridInput
abbrev n (z:GridInput):=gridSide z.w
abbrev E (z:GridInput):=Fintype.card (Wire z.n z.w)
abbrev L (z:GridInput):=input (black z.n z.w) (z.T∘Sum.inl) z.b z.pp
abbrev R (z:GridInput):=input (white z.n z.w) (z.T∘Sum.inr) z.b z.pp
theorem wire_count (z:GridInput):z.E=M z.n z.w:=(dimensions z.n z.w z.live.2.1).2.2
theorem bounded {V:Type} [Fintype V] [DecidableEq V] (z:GridInput) (k:Grid.Edge z.n→V)
    (deg:∀v,Fintype.card (Ports k v)≤4) (v:Fin (Fintype.card V)):
    Fintype.card (Ports (owner (copies z.w k)) v)≤Packing.degree (scale z.w) (4*z.w):=by
  change count _ v≤_
  rw [arity,DenseBinarySource.arity]
  exact ((Nat.mul_le_mul_left _ (deg _)).trans_eq (Nat.mul_comm ..)).trans (Nat.le_max_left ..)
def site (z:GridInput):ActiveSite where
  scale:=scale z.w
  delta:=4*z.w
  depth:=0
  pos:=Nat.mul_pos (by decide) z.live.1
  large:=(by decide:6≤131072).trans z.live.2.2.1
  E:=z.E
  V:=Fintype.card (Checkerboard.Left z.n)
  H:=Fintype.card (Checkerboard.Right z.n)
  x:=owner (black z.n z.w)
  y:=owner (white z.n z.w)
  Y:=fun _=>false
  X:=fun _=>false
  active:=by rw [wire_count];exact z.live.2.2.2.1
  left:=z.bounded _ Checkerboard.left_degree
  right:=z.bounded _ Checkerboard.right_degree
def graph (z:GridInput):OriginalGraph:=
  ⟨z.site.E,z.site.V,z.site.H,z.site.x,z.site.y,z.site.Y,z.site.X,scale z.w,4*z.w,z.p,1,[]⟩
def base (z:GridInput):Parent:=⟨z.site,z.p,1,z.site.V+z.site.H,z.site.E,fun i=>(0,i),z.graph.archive⟩
def root (z:GridInput):Root where
  base:=z.base
  b:=z.b
  positive:=z.pp
  up:=by
    change 0<(scale z.w/(4*z.w)).log2/(131072*2^0)
    simp only [pow_zero,mul_one];exact Nat.div_pos z.live.2.2.1 (by decide)
  bound:=by
    change z.E≤(D z.n+M z.n z.w)*(D z.n+M z.n z.w)/2
    rw [z.wire_count];apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    have pos:1≤D z.n:=by change 0<(z.n+1)^2;positivity
    nlinarith [Nat.mul_le_mul_left (M z.n z.w) pos]
  left:=z.L.side
  right:=z.R.side
  alignL:=fun _=>rfl
  alignR:=fun _=>rfl
def data (z:GridInput):Files.Word:=pair z.L.raw.file z.R.raw.file
def file (z:GridInput):Files.Word:=pair (pair z.graph.source (tally z.b)) z.data
theorem boot:Computes file (Root.source∘root):=by
  let old:Computes file (OriginalGraph.source∘graph):=(copy file).computes.first.first
  have frame:=old.then_ ((OriginalGraph.boot.reindex graph).computes)
  have parent:Computes file (fun z=>z.root.parent.file):=frame.second
  have p:=old.then_ ((OriginalGraph.field 5).computes.reindex graph)
  have m:=old.then_ ((OriginalGraph.field 0).computes.reindex graph)
  have header_:Computes file (fun z=>tuple z.L.params):=p.both ((copy file).computes.first.second.both (m.both (constant file []).computes))
  exact parent.both ((header_.both (copy file).computes.second.first).both (header_.both (copy file).computes.second.second))
theorem contains (z:GridInput):2^(2*z.w)≤z.file.length:=by
  let v:Fin (Fintype.card (Checkerboard.Left z.n)):=vertex (corner z.n)
  have near:=arity (black z.n z.w) v
  rw [DenseBinarySource.arity] at near
  have dim:Fintype.card (Ports (Checkerboard.graph z.n).left (vertex.symm v))≥2:=by
    change 2≤Fintype.card (Ports (Checkerboard.graph z.n).left (vertex.symm (vertex (corner z.n))))
    rw [Equiv.symm_apply_apply];exact corner_arity _ z.live.2.1
  have le:2*z.w≤count (black z.n z.w) v:=by rw [near,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ dim
  have num:=contains_words (black z.n z.w) (z.T∘Sum.inl) z.b z.pp v
  have base_:=Nat.le_mul_of_pos_right (2^count (black z.n z.w) v) z.pp
  have cap:z.L.raw.file.length≤z.file.length:=by simp only [file,data,NativeDfsLeaf.Product.pair_size];omega
  exact (Nat.pow_le_pow_right (by decide:0<2) le).trans (base_.trans (num.trans cap))
theorem probes:DensePacketRing.Timed file ((Root.stream Root.probesAt)∘root) (Root.gas∘root):=
  DensePacketRing.Timed.pre (NativeValueOracle.Capped.totalize boot) (Root.all_probes.reindex root) (fun _=>Nat.succ_pos _)
end GridInput
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.boot
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.probes
