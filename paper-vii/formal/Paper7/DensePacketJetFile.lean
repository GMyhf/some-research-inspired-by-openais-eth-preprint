import Paper7.DensePacketFamilyMachine
import Paper7.NativeDfsLagrangeOriginal

/-! Batch all prescribed probes at one node, then run the original
interpolation machine at that node's own word width and retained length. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange NativeDfsLagrange.Original PermissionModulusSchedule
open NativeDfsActive.Storage NativeValueOracle MainUniform MainUniform.SumDispatch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeGraphFrame
open scoped BigOperators Polynomial
attribute [local irreducible] Computes Prints

structure Node where
  s : ℕ
  w : ℕ
  ell : ℕ
  packs : ℕ
  cap : ℕ
  last : ℕ
  retained : ℕ
  contents : Fin (last+1) → Fin (packs+1) → Contents s w ell
  limit : ∀ h j,(contents h j).cols≤cap
  prec : 0<w
  thick : 0<ell
  room : last+1≤2^degree s

namespace Node
def unit (u : Node) (j : Fin (u.last+1)) : Family := ⟨u.s,u.w,u.ell,u.packs,u.cap,u.contents j,u.limit j⟩
def req (u : Node) (j : Fin (u.last+1)) := (u.unit j).source
def value (u : Node) (j : Fin (u.last+1)) : Element u.s u.w u.ell := ∏ k,(u.unit j).values k
def row (u : Node) (j : Fin (u.last+1)) := block u.s u.w u.ell (u.value j)
def header (u : Node) := params u.s u.w u.ell (u.last+1) u.retained
def ctx (u : Node) := pair (tuple u.header) (Records.serial (List.ofFn u.req))
def source (u : Node) := pair u.ctx (tally (u.last+1))
def gas (u : Node) := 2^u.cap+1
def data (u : Node) := (List.ofFn u.row).flatten
def at_ (u : Node) (j : ℕ) : Element u.s u.w u.ell := if h:j<u.last+1 then u.value ⟨j,h⟩ else 0
def points (u : Node) (j : Fin (u.last+1)) := NativeDfsProbe.node (PermissionModulusLift.lifted u.s) (degree u.s) u.w u.ell j.val
def polynomial (u : Node) := NativeProbes.interpolate u.points u.value
def jets (u : Node) := samples u.s u.w u.ell u.retained (fun j => u.polynomial.coeff j)

theorem data_eq (u : Node) : u.data = samples u.s u.w u.ell (u.last+1) u.at_ := by
  simp only [data,List.ofFn_eq_map,←List.flatMap_def,samples,vectors,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp only [row,at_,dif_pos j.isLt,RingFiles.block]

private theorem width_small : Small (fun u => (source u).length) (fun u => u.ell*degree u.s*u.w) := by
  have projected : Prints source (fun u => (u.unit ⟨0,Nat.zero_lt_succ _⟩).bank.shape.source) := by
    have z := (copy source).computes
    have fetched := ClausePrefix.Raw.getFin Node.req (fun u => ⟨0,Nat.zero_lt_succ _⟩)
      z.first.second (MainUniform.Numbers.const _ 0)
    exact (Capped.totalize fetched).first.first
  have zero_ := projected.then_ ((Bare.neutral false).reindex (fun u : Node => (u.unit ⟨0,Nat.zero_lt_succ _⟩).bank.shape))
  obtain ⟨A,e,lim⟩ := zero_.size_bound
  refine ⟨A,e,?_⟩
  intro u
  have h := lim u
  change (block u.s u.w u.ell 0).length ≤ _ at h
  simpa only [RingFiles.width] using h

theorem sampled : Timed source data gas := by
  let n := fun u : Node => u.last+1
  let ix := Item n
  let key_ := key ctx (n:=n)
  let job := fun z : ix => z.1.unit z.2
  have c := (copy key_).computes
  have req_ : Prints key_ (Family.source ∘ job) :=
    Capped.totalize (ClausePrefix.Raw.getFin (fun z : ix => z.1.req) Sigma.snd c.first.second c.second)
  have each := Timed.pre req_ (Family.ordinary.reindex job) (fun _ => Nat.zero_lt_succ _)
  exact Timed.collect ctx n row _ (fun _ _ => RingFiles.width ..) width_small (fun _ => Nat.zero_lt_succ _) (fun _ => Nat.zero_lt_succ _) each

private theorem short : Small (fun u => (source u).length) (fun u => (data u).length) := by
  have n : Small (fun u => (source u).length) (fun u => u.last+1) := by
    apply (Small.same _).of_le
    intro u;simp only [source,Product.pair_size,tally,List.length_replicate];omega
  apply (width_small.mul n).of_le
  intro u
  rw [data_eq,samples,vector_length]
  exact le_of_eq (by unfold NativeJetStore.size;ring)

theorem ordinary : Timed source jets gas := by
  let suffix := fun u => pair (data u) (source u)
  have c := copy suffix
  have ns (i : Fin 5) : Prints suffix (fun u => tally (u.header i)) := c.second.first.first.then_ (tuple_field header i)
  have data_ : Prints suffix (fun u => samples u.s u.w u.ell (u.last+1) u.at_) := c.first.congr data_eq
  have raw := frame suffix (by decide : 5≤252) header _ ns data_
  obtain ⟨D,o,F,A,d,clock,interp⟩ := Original.original
  have emit_ : Prints suffix jets := by
    apply raw.raw clock
    intro u
    have vals : (fun i : Fin (u.last+1) => u.at_ i.val)=u.value := by funext j;simp [at_,j.isLt]
    have result := interp u.s u.w u.ell (u.last+1) u.retained u.prec u.thick (Nat.zero_lt_succ _) u.room u.at_
    dsimp only at result
    rw [vals] at result
    exact result
  exact sampled.post emit_ short (fun _ => Nat.zero_lt_succ _)

end Node
end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.Node.sampled
#print axioms Paper7.DensePacketRing.Node.ordinary
