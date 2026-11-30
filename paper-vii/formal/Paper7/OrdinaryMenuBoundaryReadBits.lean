import Paper7.OrdinaryMenuBoundaryEnumeration
import Paper7.AlgebraProbeBits
import Paper7.AlgebraNativeScalarWord

/-! A high bit is taken from the selected positive-layout ordinate at
its actual precision. The low zeros follow from the original integral
coefficient divisibility on that very same packing. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original
open OrdinaryMenuDecode NativePackets NativeMesh NativePole NativeShadow NativeNetwork NativeBudget NativeOrder
open PermissionModulusSchedule PermissionJetRingRegisters TruncatedProbeMenu
open scoped Classical Polynomial
attribute [local irreducible] PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
def word (q:(shape three).Coord) : FinitePrecision.Word ((shape three).width q.1.1) :=
  let g:=grid three q.1.1.1
  array g.f g.hm g.deg (g.ordinate (RootJob.point three q.1.1) q.1.2.val) 0 q.2.val
def bit (q:(shape three).Bit) := (word three q.1).val.testBit q.2.val
theorem available (q:(shape three).Point) : cut q.1≤(shape three).width q := by
  let g:=grid three q.1
  let t:=RootJob.point three q
  let m:=q.1.l.M
  have more:m≤8*m*(g.s.a+1):=by nlinarith only [Nat.zero_le (m*g.s.a)]
  change m/(4*2^q.1.l.a)≤g.z.p+(8*height m g.z.u*NativeBudget.scale t+8*m*(g.s.a+1))
  have h:=Nat.div_le_self m (4*2^q.1.l.a)
  omega
theorem low_bit (q:(shape three).Bit) (at_:q.2.val<cut q.1.1.1.1) : bit three q=false := by
  let p:=q.1.1.1
  let j:=p.1
  let g:=grid three j
  let t:=RootJob.point three p
  let x:=(localPoly g.F t).eval (g.arg q.1.1.2.val)
  let w:=(shape three).width p
  let c:=cut j
  let i:Fin (n0 j.l.scale+1):=Fin.cast (dim j.l.scale) q.1.2
  let basis:=g.basis
  let k:=((finCongr g.deg).symm i,(0:Fin 1))
  have power:(2:g.A)^c∣x:=integral_power three j _ (exponent three j) NativeDfsSchedule.Point.coordinate t _
  have coord:word three q.1=ProbeBits.coord basis w k (NativeWords.reduce g.A w x):=by
    change array g.f g.hm g.deg (Placed.reduceAt g.f w 1 x) (0:Fin 1) i=_
    rw [component]
    exact NativeWordJet.original_coordinate g.f g.hm g.deg w 1 (NativeWords.reduce g.A w x) i 0
  obtain ⟨y,hy⟩:=power
  have mapped:(2:NativeWords.Word g.A w)^c∣NativeWords.reduce g.A w x:=by
    refine ⟨NativeWords.reduce g.A w y,?_⟩
    rw [hy,map_mul,map_pow,map_ofNat]
  apply ProbeBits.low_zero _ c (available three p) _ at_
  rw [coord]
  exact ProbeBits.coord_power (ProbeBits.coord basis w k) mapped
theorem actual_bit (q:(shape three).Group) :
    reply three q=bit three ⟨(shape three).coordinate q,(shape three).digit q⟩ := by
  let a:=hit three q
  let g:=grid three a.job
  have eq_:=value three a.job a.ticket
  change (array g.f g.hm g.deg _ 0 a.coordinate.val).val.testBit a.digit.val=
    (array g.f g.hm g.deg (g.ordinate a.point a.probe.val) 0 a.coordinate.val).val.testBit a.digit.val
  exact congrArg (fun v=>(array g.f g.hm g.deg v 0 a.coordinate.val).val.testBit a.digit.val) eq_.symm
theorem furnished : Flag ((shape three).midBit (reply three)) (bit three) :=
  (programs three).read (reply three) (bit three) (low_bit three)
    (fun z=>(actual_bit three ((shape three).member z)).trans (congrArg (bit three) ((shape three).location z)))
theorem origin (j:Job (δ:=δ)) :
    let g:=grid three j
    array g.f g.hm g.deg (Placed.reduceAt g.f g.z.p g.z.ell (contraction g.N)) 0 0=
      (j.models:FinitePrecision.Word g.z.p) := by
  let g:=grid three j
  change array g.f g.hm g.deg (Placed.reduceAt g.f g.z.p 1 (contraction g.N)) 0 0=_
  rw [models three j]
  have h:=Placed.coords g.f g.hm g.deg g.z.p 1 (j.models:g.A) (0:Fin 1) (0:Fin (_+1))
  exact h.trans ((congrArg (reduce g.z.p) (NativeOrder.scalar_coordinate g.hm (by have:=g.deg;omega)
    (by decide:0<1) j.models)).trans (map_natCast ..))
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.low_bit
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.furnished
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.origin
