import T2TannerBasisFullCharge

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.PhysicalGreedy

/-- Compare both physical nested searches to a uniform numerical envelope.
   Visit counts are kept out of the space expression. -/
structure T2TannerFileEnvelope (f : SearchSource TannerLeaf) (s : TannerLeaf)
    (point : Word) (inner : PackedInner) (z o i : Nat) : Prop where
  pointBytes : point.length ≤ z
  innerBytes : inner.seed.source.length ≤ z
  innerWidth : actualInnerWidth inner.state ≤ z
  innerBody : inner.state.body.length ≤ z
  innerRw : inner.state.rw ≤ z
  outerRw : f.rw s ≤ z
  dataBytes : (f.dataFields s).2.length ≤ z
  beginBytes : (f.state s 0).encode.length ≤ z
  limitBytes : (f.state s (f.limit s)).encode.length ≤ z
  outerBytes : (f.src s).length ≤ z
  endBytes : (f.endBank s).encode.length ≤ z
  outerSteps : f.limit s ≤ o
  innerSteps : inner.state.limit ≤ i

def T2TannerEnvelopeInnerPoint (r : ActualTannerInnerBudget) (z : Nat) : Nat :=
  r.C*(z+4)^r.e+r.M*(4*z+z+3)^r.f

def T2TannerEnvelopeInnerClock (r : ActualTannerInnerBudget) (z i : Nat) : Nat :=
  r.A*(z+1)^r.a + 1 +
    (r.K*(z+z+1)^r.h+i*(116*(z+1)+28*T2TannerEnvelopeInnerPoint r z)+1+r.L*(z+1)^r.b)

def T2TannerEnvelopeInnerSpace (r : ActualTannerInnerBudget) (z : Nat) : Nat :=
  max (r.A*(z+1)^r.a)
    (max (max (r.K*(z+z+1)^r.h) (116*(z+1)+16*T2TannerEnvelopeInnerPoint r z))
      (r.L*(z+1)^r.b))

def T2TannerEnvelopeClock (r : ActualTannerSearchBudget) (z o i : Nat) : Nat :=
  let prep := r.A*(z+1)^r.a
  let T := prep+1+T2TannerEnvelopeInnerClock r.core z i+1+r.L*2^r.b
  let sigma := 6*z+4+z+4
  let fixed := r.K*(z+z+1)^r.h
  let setup := r.X*(z+1)^r.x
  let each := r.C*(sigma+4)^r.e
  let retire := r.Y*(z+1)^r.y
  setup+1+fixed+o*(116*(sigma+1)+28*(each+T))+1+retire

def T2TannerEnvelopeSpace (r : ActualTannerSearchBudget) (z : Nat) : Nat :=
  let prep := r.A*(z+1)^r.a
  let W := max (max prep (T2TannerEnvelopeInnerSpace r.core z)) (r.L*2^r.b)
  let sigma := 6*z+4+z+4
  let fixed := r.K*(z+z+1)^r.h
  let setup := r.X*(z+1)^r.x
  let each := r.C*(sigma+4)^r.e
  let retire := r.Y*(z+1)^r.y
  max (max setup (max fixed (116*(sigma+1)+16*(each+W)))) retire

theorem t2_tanner_nested_clock_under_envelope (r : ActualTannerSearchBudget)
    (f : SearchSource TannerLeaf) (s : TannerLeaf) (point : Word) (inner : PackedInner)
    (z o i : Nat) (h : T2TannerFileEnvelope f s point inner z o i) :
    r.clock f s point inner ≤ T2TannerEnvelopeClock r z o i := by
  cases h
  unfold ActualTannerSearchBudget.clock T2TannerEnvelopeClock
    ActualTannerInnerBudget.clock T2TannerEnvelopeInnerClock
    ActualTannerInnerBudget.pointTime T2TannerEnvelopeInnerPoint
  dsimp only
  gcongr

theorem t2_tanner_nested_space_under_envelope (r : ActualTannerSearchBudget)
    (f : SearchSource TannerLeaf) (s : TannerLeaf) (point : Word) (inner : PackedInner)
    (z o i : Nat) (h : T2TannerFileEnvelope f s point inner z o i) :
    r.space f s point inner ≤ T2TannerEnvelopeSpace r z := by
  cases h
  unfold ActualTannerSearchBudget.space T2TannerEnvelopeSpace
    ActualTannerInnerBudget.space T2TannerEnvelopeInnerSpace
    ActualTannerInnerBudget.pointTime T2TannerEnvelopeInnerPoint
  dsimp only
  gcongr

#print axioms t2_tanner_nested_clock_under_envelope
#print axioms t2_tanner_nested_space_under_envelope
end SharpETH.GeneralSender.ClauseBank
