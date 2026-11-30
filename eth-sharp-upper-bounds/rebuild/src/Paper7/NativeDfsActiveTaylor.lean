import Paper7.NativeDfsActiveProbe
import Paper7.NativeDfsFileTerms
/-! The input contains the complete collected probe blocks, in the
finite index order fixed by the original point. The ordinary
interpolator regenerates its modulus from the root scale and writes
each required Taylor coefficient exactly once. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsLagrange NativeDfsLagrange.Original
open NativeDfsSchedule NativeDfsLeaf FinitePrecision PermissionModulusSchedule PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def NodePoint.algebra (z:NodePoint):Type:=RingFiles.Element z.parent.site.scale (z.sheet 7) z.parent.ell
section Record
attribute [local irreducible] NodePoint.algebra
structure Sampled where
  node:NodePoint
  positive:0<node.parent.p
  jet:0<node.parent.ell
  scaled:node.parent.site.E≤node.parent.site.scale*node.parent.site.scale/2
  y:ℕ→node.algebra
end Record

abbrev Sampled.z (v:Sampled):=v.node
abbrev Sampled.s (v:Sampled):=v.z.parent.site.scale
abbrev Sampled.w (v:Sampled):=v.z.sheet 7
abbrev Sampled.ell (v:Sampled):=v.z.parent.ell
abbrev Sampled.N (v:Sampled):=v.z.sheet 8
abbrev Sampled.d (v:Sampled):=v.z.sheet 6
abbrev Sampled.f (v:Sampled):=PermissionModulusLift.lifted v.s
def Sampled.data (v:Sampled):Word:=samples v.s v.w v.ell v.N v.y
def Sampled.file (v:Sampled):Word:=Files.pair v.z.file v.data
def Sampled.P (v:Sampled):=NativeProbes.interpolate (fun i:Fin v.N=>NativeDfsProbe.node v.f (degree v.s) v.w v.ell i.val) (fun i=>v.y i.val)
def Sampled.block (v:Sampled) (j:ℕ):=array v.f (PermissionModulusLift.monic v.s) (real_degree v.s) (v.P.coeff j)
def Sampled.result (v:Sampled):Word:=vectors v.w v.ell (degree v.s) v.d v.block

theorem Sampled.pointField (j:Fin 9):Prints Sampled.file (fun v=>tally (v.z.sheet j)):=
  (copy Sampled.file).first.then_ ((NodePoint.field j).reindex Sampled.node)
theorem Sampled.parentField (j:Fin 9):Prints Sampled.file (fun v=>tally (v.z.parent.fields j)):=
  (copy Sampled.file).first.first.then_ ((field j).reindex (fun v:Sampled=>v.z.parent))
theorem Sampled.headers (i:Fin 5):Prints Sampled.file (fun v=>tally (params v.s v.w v.ell v.N v.d i)):=by
  fin_cases i
  · exact Sampled.parentField 3
  · exact Sampled.pointField 7
  · exact Sampled.parentField 7
  · exact Sampled.pointField 8
  · exact Sampled.pointField 6

theorem Sampled.lagrange:Prints Sampled.file Sampled.result:=by
  let opts:=fun v:Sampled=>params v.s v.w v.ell v.N v.d
  have ask:=Files.frame Sampled.file (by decide:5≤252) opts Sampled.data Sampled.headers (copy Sampled.file).second
  obtain ⟨D,o,F,A,e,clk,interp⟩:=NativeDfsLagrange.Original.original
  apply ask.raw clk;intro v
  let s:=v.z.parent.site
  have hw:0<v.w:=by change 0<v.z.parent.p+NativeBudget.extra s.E v.z.point;exact Nat.add_pos_left v.positive _
  have lg:0<(s.scale/s.delta).log2:=(show 0<6 by decide).trans_le s.large
  have bound:=probe_capacity s.scale s.delta s.depth s.E lg s.active v.scaled
  exact interp v.s v.w v.ell v.N v.d hw v.jet (show 0<v.N from Nat.add_pos_left (by decide:0<1) _) bound v.y

theorem Sampled.extent:Prints Sampled.file (fun v=>tally (degree v.s)):=by
  let sub:=fun v:Sampled=>(⟨v.s,v.w,v.ell,0,Nat.two_pow_pos _⟩:Probe.Data)
  have params (i:Fin 4):Prints Sampled.file (fun v=>tally ((sub v).v i)):=by
    fin_cases i
    · exact Sampled.parentField 3
    · exact Sampled.pointField 7
    · exact Sampled.parentField 7
    · exact constant Sampled.file []
  have source:=tuple_written Sampled.file (fun v=>(sub v).v) params
  have e:=source.then_ (Probe.field_n.reindex sub)
  exact e.successor.congr (fun v=>congrArg tally (dim v.s).symm)

theorem Sampled.coordinates:Prints Sampled.file (fun v=>tally (v.ell*degree v.s)):=by
  let ns:=fun v:Sampled=>![v.ell,degree v.s]
  have ps (j:Fin 2):Prints Sampled.file (fun v=>tally (ns v j)):=by fin_cases j;exact Sampled.parentField 7;exact Sampled.extent
  exact (Files.term Sampled.file (by decide:2≤252) ns ps ((Term.var 0).times (.var 1))).congr
    (fun z=>congrArg tally (Term.times_value ..))
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Sampled.lagrange
