import Paper7.DenseOriginalProbeFile
import Paper7.DenseTaperedBatch
import Paper7.NativeDfsHermiteFrame

/-! A root caches the creation-time integer marginals once, then the
dyadic menu selects real retained points in its original order. Each
node uses its prescribed address, multiplicity, modulus and precision. -/
noncomputable section
namespace Paper7.DenseCreation
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive
open NativeDfsLagrange.Original NativeDfsSchedule NativePackets NativeMesh MainUniform MainUniform.Numbers MainUniform.SumDispatch
open DensePacketRing NativeDfsOrigin.Table
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

structure Root where
  base : NativeDfsActive.Parent
  b : ℕ
  positive : 0<base.p
  up : 0<base.u
  bound : base.site.E≤base.site.scale*base.site.scale/2
  left : DenseMarginalFile.Side base.site.E 2 base.p
  right : DenseMarginalFile.Side base.site.E 2 base.p
  alignL : ∀e,(left.owner e).val=(base.site.x e).val
  alignR : ∀e,(right.owner e).val=(base.site.y e).val

namespace Root
def parent (x : Root) := {x.base with ell:=1}
def live (x : Root) : Recovery.Live := ⟨x.parent,x.positive,x.up⟩
def L (x : Root) : SideInput := ⟨x.base.site.E,x.base.p,x.b,x.positive,x.left⟩
def R (x : Root) : SideInput := ⟨x.base.site.E,x.base.p,x.b,x.positive,x.right⟩
def source (x : Root) := pair x.parent.file (pair x.L.source x.R.source)
def archive (x : Root) := pair x.parent.file (pair x.L.archive x.R.archive)
def point (x : Root) (t : x.parent.points) : OriginalPoint :=
  ⟨⟨x.parent,t⟩,x.b,x.positive,x.bound,x.left,x.right,x.alignL,x.alignR⟩
def menuSize (x : Root) := 2^(x.base.site.a+1)
def gas (x : Root) := 2^(2^x.base.site.a)+1
abbrev Ix := Item menuSize
def key_ := key archive (n:=menuSize)
def kept (z : Ix) := Point.Menu.keep z.1.base.site.a z.1.parent.u z.2
def pick (z : Ix) : z.1.parent.points := if h:kept z then
  ⟨Point.Menu.slot z.2,(Point.Menu.retained _).mp ((NativePhysicalSlots.member ..).mpr h)⟩ else z.1.live.t

def at_ (z : Ix) := z.1.point (pick z)
def data (z : Ix) := (at_ z).request.node.data
def jets (z : Ix) := (at_ z).request.node.jets

theorem fresh : Computes source archive := (copy source).computes.first.both
  (((copy source).computes.second.first.then_ (SideInput.computed.reindex L)).both
    ((copy source).computes.second.second.then_ (SideInput.computed.reindex R)))

theorem field_ (i : Fin 7) : N archive (fun x=>x.live.H.params i) :=
  (copy archive).computes.first.then_ ((Recovery.headers i).computes.reindex live)

theorem count_ : N archive menuSize := by
  apply (plus (field_ 1) (field_ 1)).congr
  intro x;apply congrArg tally;change 2^x.base.site.a+2^x.base.site.a=2^(x.base.site.a+1)
  rw [pow_succ,Nat.mul_two]

theorem flag : Computes key_ (fun z=>[kept z]) := by
  have old := SumDispatch.source archive menuSize
  have dig := ordinal archive menuSize
  have divisor := NativePublicNumbers.power_from archive (fun x=>x.parent.u) (fun x=>2^x.base.site.a)
    (fun x=>Nat.pow_le_pow_right (by decide : 0<2) (Point.coordinate (l:=(x.base.site.scale/x.base.site.delta).log2) (j:=x.base.site.depth)))
    (NativeValueOracle.Capped.totalize (field_ 3)) (NativeValueOracle.Capped.totalize (field_ 1))
  have den := old.then_ (divisor.computes.reindex Sigma.fst)
  have mod_ := rem_ dig den (fun _=>Nat.two_pow_pos _)
  apply (lt_ (const key_ 0) mod_).congr
  intro z;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  change decide (0<z.2.val%2^z.1.parent.u)=true ↔ decide (z.2.val%2^z.1.parent.u≠2^z.1.base.site.a%2^z.1.parent.u)=true
  have dvd_ : 2^z.1.parent.u∣2^z.1.base.site.a := pow_dvd_pow 2 (Point.coordinate (l:=(z.1.base.site.scale/z.1.base.site.delta).log2) (j:=z.1.base.site.depth))
  simp only [Nat.mod_eq_zero_of_dvd dvd_,decide_eq_true_eq,Nat.pos_iff_ne_zero]

theorem chosen : N key_ (fun z=>(pick z).val.val) := by
  apply (chooseN flag (ordinal archive menuSize) (const key_ 1)).congr
  intro z;apply congrArg tally
  change (if kept z then z.2.val else 1)=(pick z).val.val
  by_cases h:kept z=true
  · simp only [pick,dif_pos h,if_pos h];exact (Point.Menu.val_slot _).symm
  · simp only [pick,dif_neg h,if_neg h];exact z.1.live.one.symm

theorem node_file : Computes key_ (fun z=>(at_ z).q.file) := (copy key_).computes.first.first.both chosen

theorem prepared : Computes key_ (fun z=>(at_ z).request.archive) := by
  have h := node_file
  have numbers := h.then_ (OriginalPoint.public_.reindex (fun z=>(at_ z).q))
  have positions := h.then_ (Physical.Source.original.reindex (fun z=>(at_ z).q))
  exact (numbers.both positions).both (copy key_).computes.first.second

theorem sampled : Timed key_ data (gas ∘ Sigma.fst) :=
  Timed.pre (NativeValueOracle.Capped.totalize (prepared.then_ (Packed.prepare_node.reindex (fun z=>(at_ z).request))))
    (Node.sampled.reindex (fun z=>(at_ z).request.node)) (fun _=>Nat.zero_lt_succ _)

theorem retained : Timed key_ jets (gas ∘ Sigma.fst) :=
  Timed.pre (NativeValueOracle.Capped.totalize (prepared.then_ (Packed.prepare_node.reindex (fun z=>(at_ z).request))))
    (Node.ordinary.reindex (fun z=>(at_ z).request.node)) (fun _=>Nat.zero_lt_succ _)

end Root
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.Root.fresh
#print axioms Paper7.DenseCreation.Root.retained
