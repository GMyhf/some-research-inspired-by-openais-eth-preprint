import Paper7.MainUniformScheduledLeaf
import Paper7.NativeDfsFileBounds

/-! Absorb the physical work tape for corrections and simultaneous group
addresses in the proved MAIN visit bound, including the original costs of
constructing its data and preserving the source for all callbacks. -/
noncomputable section
namespace Paper7.MainUniform.ScheduledLeaf
open MainSparse MainVisits MainLayout NativeDfsControl NativeDfsControl.Files
open NativeDfsActive.Storage NativeValueOracle.Capped WorkTape TupleScan ScanLayout
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem rescale {α:Type} {n f:α→ℕ} {x y:α→Word} (fee:Small n f) (machine:Priced f x y):Priced n x y:=by
  obtain ⟨D,o,C,d,go⟩:=machine;obtain ⟨K,e,bound⟩:=fee.polynomial C d
  exact ⟨D,o,K,e,fun a=>by obtain ⟨t,ht,ok⟩:=go a;exact ⟨t,ht.trans (bound a),space_mono ok (bound a)⟩⟩

namespace Large
def scale (p:Large):ℕ:=p.source.length+work p.V
def base (p:Large):Base:=p.leaf.warm.base ∅
def D (p:Large):ℕ:=(p.s.r*p.s.r)^p.s.Q
def C (p:Large):ℕ:=2*p.V/(p.s.r*p.s.L)
def w (p:Large):ℕ:=2*p.V/p.s.r
theorem dim (p:Large):p.base.m.slots≤p.C ∧ p.base.m.rad=2*p.D+1 ∧ p.base.limit=p.w:=by
  have count_:=dimensions p.c p.s.lo (p.s.R-1) p.leaf.start
  have bad:(badIDs p.c p.s.lo (p.s.R-1)).card=binomialTail p.s.Q p.s.r p.s.lo (p.s.R-1):=by
    have e:=Fintype.card_congr (badFiber p.c p.s.lo (p.s.R-1))
    simpa only [Fintype.card_coe,Packing.BadRows,measurement_count,Fintype.card_fin] using e
  have sz:p.c.Size=p.D:=count_.2.2
  have copies:=p.c.packed.1
  rw [sz] at copies
  have cert: p.c.copies*(3*p.s.r^2*p.s.L*binomialTail p.s.Q p.s.r p.s.lo (p.s.R-1))≤2*(3*p.V):=
    (Nat.mul_le_mul_left _ p.ready.tail).trans (copies.trans (Nat.mul_le_mul_left 2 p.sites))
  refine ⟨?_,congrArg (fun z=>2*z+1) sz,rfl⟩
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos p.ready.groups p.ready.logpos)).mpr
  change p.s.r*(p.c.copies*(badIDs p.c p.s.lo (p.s.R-1)).card)*(p.s.r*p.s.L)≤2*p.V
  rw [bad];nlinarith only [cert]

theorem raw_budget (p:Large):p.leaf.warm.cap≤(work p.V)^2 ∧ p.leaf.warm.table.C≤work p.V:=by
  let pow_:=(2*p.D+1)^p.C
  let a:=corrections p.V p.s.q
  let h:=2*p.s.Q*p.s.r
  let b:=2^p.w
  have form:work p.V=h*a*pow_*b:=rfl
  have hpos:0<h:=Nat.mul_pos (Nat.mul_pos (by decide) p.ready.nodes) p.ready.groups
  have apos:0<a:=by dsimp [a];rw [Corrections.original_count];exact Corrections.total_pos ..
  have ppos:0<pow_:=Nat.pow_pos (Nat.succ_pos _)
  have bpos:0<b:=Nat.two_pow_pos _
  have h_a:1≤h*a:=Nat.mul_pos hpos apos
  have pb:pow_*b≤work p.V:=by rw [form,Nat.mul_assoc (h*a)];exact Nat.le_mul_of_pos_left _ h_a
  have ca:p.base.m.count≤pow_:=by
    change p.base.m.rad^p.base.m.slots≤_;rw [p.dim.2.1];exact Nat.pow_le_pow_right (Nat.succ_pos _) p.dim.1
  constructor
  · apply p.base.price.trans
    calc p.base.m.count^2*2^p.base.limit≤pow_^2*b:=by rw [p.dim.2.2];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ca 2)
         _≤(pow_*b)^2:=by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide:2≠0) b)
         _≤_:=Nat.pow_le_pow_left pb 2
  · change Corrections.total p.V p.s.q≤_;rw [←Corrections.original_count,form]
    exact (((Nat.le_mul_of_pos_left a hpos).trans (Nat.le_mul_of_pos_right (h*a) ppos)).trans (Nat.le_mul_of_pos_right (h*a*pow_) bpos))

theorem inputSmall:Small scale (fun p=>p.source.length):=(Small.same scale).of_le (fun _=>Nat.le_add_right ..)
theorem timeSmall:Small scale (fun p=>work p.V):=(Small.same scale).of_le (fun _=>Nat.le_add_left ..)
theorem bill:Small scale (fun p=>p.leaf.bill):=by
  have raw:=inputSmall.written (totalize header)
  have warm:=raw.written (totalize (MarkedIncidence.Source.firstNode.reindex leaf))
  have tape:=warm.written (totalize (NodeTerms.Node.table_.reindex (fun p:Large=>p.leaf.warm)))
  have cap:Small scale (fun p=>p.leaf.warm.cap):=by
    apply (timeSmall.mul timeSmall).of_le;intro p;simpa only [sq] using p.raw_budget.1
  have count:=timeSmall.of_le (fun p=>p.raw_budget.2)
  exact raw.add (((warm.add tape).add cap).add count)

theorem compiler:Priced scale source (MarkedIncidence.Source.output∘leaf):=
  after (accounted header (fun _=>Nat.le_add_right ..)) (rescale bill (on_ MarkedIncidence.Source.compiled leaf))
end Large
end Paper7.MainUniform.ScheduledLeaf
#print axioms Paper7.MainUniform.ScheduledLeaf.Large.raw_budget
#print axioms Paper7.MainUniform.ScheduledLeaf.Large.compiler
