import Paper7.OrdinaryMenuRootAddresses
import Paper7.AlgebraProbeBits
import Paper7.AlgebraNativeScalarWord

/-! Genuine low zeroes for the published signed placement, followed by
the exact scalar lookup in the same extension as the complete queries. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuDecode
open NativePackets NativeMesh NativePole NativeShadow NativeNetwork NativeBudget NativeOrder
open PermissionModulusSchedule PermissionJetRingRegisters TruncatedProbeMenu SourceFormula
open scoped Classical Polynomial
attribute [local irreducible] PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
theorem integral_power(j:RootJob δ)(A:Type)[CommRing A][Algebra Base A]
    {k u:ℕ}(same:k=j.l.a)(hu:u≤k)(t:Points k u)(z:A):
    let G:=j.atExponent A k same
    (2:A)^(cutoff_ j)∣(localPoly G t).eval z:=by
  subst k
  change (2:A)^(cutoff_ j)∣(localPoly (j.atExponent A j.l.a rfl) t).eval z
  rw [local_eval]
  let i:Fin j.l.a:=⟨_,t.property.2.trans_le hu⟩
  have pow:=OrdinaryMenuPublic.completed (sideOwner j.l.p.F) (rows j.l.p) (cols j.l.p)
    (SourceFormula.physicalTable j.l.p.F (fun _ _=>(1:A))) (places j.l.p) j.l.pos j.l.room i t.val z
    (algebraMap Base A) (NativeShadow.active t)
  have m:=j.masses A _ rfl
  change (2:A)^(j.l.M/16)∣_
  rw [←congrArg (fun n:ℕ=>(2:A)^(n/16)) m]
  exact pow

theorem window(q:Place three):cutoff_ q.1≤nominal three q:=by
  let g:=q.1.grid three;let t:=point three q;let m:=q.1.l.M
  have one:m≤8*m*(g.s.a+1):=by nlinarith only [Nat.zero_le (m*g.s.a)]
  change m/16≤g.z.p+(8*height m g.z.u*NativeBudget.scale t+8*m*(g.s.a+1))
  have:=Nat.div_le_self m 16;omega

abbrev Coord:=At (fun q:SiteProbe (δ:=δ) three=>fieldN q.1.1)
abbrev Bit_:=At (fun q:Coord (δ:=δ) three=>nominal three q.1.1)
def valueWord(q:Coord three):FinitePrecision.Word (nominal three q.1.1):=
  let g:=q.1.1.1.grid three;let t:=point three q.1.1
  array g.f g.hm g.deg (g.ordinate t q.1.2.val) 0 q.2.val
def bit_(q:Bit_ three):Bool:=(valueWord three q.1).val.testBit q.2.val
theorem low(q:Bit_ (δ:=δ) three)(lt_:q.2.val<cutoff_ q.1.1.1.1):bit_ three q=false:=by
  let p:=q.1.1.1;let j:=p.1;let g:=j.grid three;let t:=point three p
  let x:=(localPoly g.F t).eval (g.arg q.1.1.2.val)
  let w:=nominal three p;let c:=cutoff_ j
  let i:Fin (n0 j.l.scale+1):=Fin.cast (dim j.l.scale) q.1.2
  let basis:=g.basis;let k:=((finCongr g.deg).symm i,(0:Fin 1))
  have power:(2:g.A)^c∣x:=integral_power j _ (j.exponent three) NativeDfsSchedule.Point.coordinate t _
  have left_:valueWord three q.1=ProbeBits.coord basis w k (NativeWords.reduce g.A w x):=by
    change array g.f g.hm g.deg (Placed.reduceAt g.f w 1 x) (0:Fin 1) i=_
    rw [component]
    exact NativeWordJet.original_coordinate g.f g.hm g.deg w 1 (NativeWords.reduce g.A w x) i 0
  obtain ⟨y,hy⟩:=power
  have mapped:(2:NativeWords.Word g.A w)^c∣NativeWords.reduce g.A w x:=by
    refine ⟨NativeWords.reduce g.A w y,?_⟩
    rw [hy,map_mul,map_pow,map_ofNat]
  apply ProbeBits.low_zero _ c (window three p) _ lt_
  rw [left_]
  exact ProbeBits.coord_power (ProbeBits.coord basis w k) mapped

def scalar(j:RootJob δ):=NativeBinary.encode (j.l.p.n+1) (j.models:FinitePrecision.Word (j.l.p.n+1))
theorem count_coordinate(j:RootJob δ):let g:=j.grid three
    array g.f g.hm g.deg (Placed.reduceAt g.f g.z.p g.z.ell (contraction g.N)) 0 0=(j.models:FinitePrecision.Word g.z.p):=by
  let g:=j.grid three;change array g.f g.hm g.deg (Placed.reduceAt g.f g.z.p 1 (contraction g.N)) 0 0=_
  rw [j.count three]
  have eq:=Placed.coords g.f g.hm g.deg g.z.p 1 (j.models:g.A) (0:Fin 1) (0:Fin (_+1))
  exact eq.trans ((congrArg (reduce g.z.p) (NativeOrder.scalar_coordinate g.hm (by have:=g.deg;omega)
    (by decide:0<1) j.models)).trans (map_natCast ..))

end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.low
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.count_coordinate
