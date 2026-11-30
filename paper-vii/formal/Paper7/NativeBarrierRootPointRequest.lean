import Paper7.NativeDfsGeneralPointFile
import Paper7.NativeDfsPublicProbePayload
import Paper7.NativeDfsHermitePointRecords
import Paper7.NativeBarrierProbeChart
import Paper7.NativeDfsPolynomialFiles

/-! A point request keeps the original parent header and switches.
All extension coefficients, zero arrays, nominal widths and probe
parameters are produced from those original numerical fields. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin.Table
open NativeBarrier NativeBarrierSeats NativeBarrierHost NativePackets NativeMesh NativeBudget
open PermissionJetRingRegisters NativeDfsLagrange.Original PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Root where
  s:ℕ
  h:ℕ
  k:ℕ
  c:ℕ
  u:ℕ
  p:ℕ
  ell:ℕ
  γ:SourceSeats.Word (k+1) 64
  copies:Ports h↪Fin c
  switch:Ports h→Bool
  p_positive:0<p
  ell_positive:0<ell

def Root.M (r:Root):ℕ:=wires (SourceSeats.full (r.k+1) (pages (r.k+1) 64 r.c))
def Root.L (r:Root):ℕ:=2^(r.k+1)
def Root.C (r:Root):ℕ:=r.ell*(n0 r.s+1)
def Root.parent (r:Root):Parent:=⟨r.M,r.k+1,r.u,r.p,r.C,r.p_positive⟩
def Root.params (r:Root):Fin 3→ℕ:=![r.s,r.ell,r.h]
def Root.source (r:Root):List Bool:=pair r.parent.source (pair (tuple r.params) (NativeBarrierSource.switches r.switch))
def Root.N (r:Root):ℕ:=r.M*(2*r.L-1)+1

structure Point where
  root:Root
  t:Points (root.k+1) root.u
  room:root.N≤2^(degree root.s)

def Point.source (q:Point):List Bool:=pair q.root.source (tally q.t.val.val)
def Point.w (q:Point):ℕ:=q.root.p+extra q.root.M q.t
def Point.d (q:Point):ℕ:=count (height q.root.M q.root.u) q.t
def Point.v (q:Point):Fin 11→ℕ:=NativeGeneralPoint.output q.root.M q.root.p q.root.C q.t
def Point.header (q:Point):List Bool:=rawSource (by decide:11≤252) q.v []
def Point.zero (q:Point):NativeDfsActive.Probe.Data:=⟨q.root.s,q.w,q.root.ell,0,Nat.two_pow_pos _⟩
def Point.data_ (q:Point):NativeBarrierProbes.Data where
  w:=q.w
  ell:=q.root.ell
  n:=n0 q.root.s
  h:=q.root.h
  k:=q.root.k
  r:=64
  c:=q.root.c
  γ:=q.root.γ
  copies:=q.root.copies
  switch:=q.root.switch
  f:=PermissionModulusLift.lifted q.root.s
  monic:=PermissionModulusLift.monic q.root.s
  degree:=real_degree q.root.s
  t:=q.t.val

theorem Point.count_probes (q:Point):q.data_.probeCount=q.root.N:=by
  change q.root.M*(2^(q.root.k+2)-1)+1=q.root.M*(2*2^(q.root.k+1)-1)+1
  rw [show q.root.k+2=(q.root.k+1)+1 by omega,pow_succ']

attribute [local irreducible] Root.M Root.C n0

theorem Point.root_file:Prints Point.source (fun q=>q.root.source):=
  fst_ (fun q:Point=>q.root.source) (fun q=>tally q.t.val.val)

theorem Point.parent_file:Prints Point.source (fun q=>q.root.parent.source):=
  Point.root_file.then_ (fst_ (fun q:Point=>q.root.parent.source)
    (fun q=>pair (tuple q.root.params) (NativeBarrierSource.switches q.root.switch)))

theorem Point.rest_file:Prints Point.source
    (fun q=>pair (tuple q.root.params) (NativeBarrierSource.switches q.root.switch)):=
  Point.root_file.then_ (snd_ (fun q:Point=>q.root.parent.source)
    (fun q=>pair (tuple q.root.params) (NativeBarrierSource.switches q.root.switch)))

theorem Point.parent_field (j:Fin 7):Prints Point.source (fun q=>tally (q.root.parent.params j)):=
  Point.parent_file.then_ (rawTerm (by decide:7≤252) (fun q:Point=>q.root.parent.params) (fun _=>[]) (.var j))

theorem Point.root_field (j:Fin 3):Prints Point.source (fun q=>tally (q.root.params j)):=
  (Point.rest_file.then_ (fst_ (fun q:Point=>tuple q.root.params)
    (fun q=>NativeBarrierSource.switches q.root.switch))).then_ (tuple_field (fun q:Point=>q.root.params) j)

theorem Point.switch_file:Prints Point.source (fun q=>NativeBarrierSource.switches q.root.switch):=
  Point.rest_file.then_ (snd_ (fun q:Point=>tuple q.root.params)
    (fun q=>NativeBarrierSource.switches q.root.switch))

def Point.geometry (q:Point):NativeGeneralPoint.Request:=⟨q.root.M,q.root.k+1,q.root.u,q.root.p,q.root.C,q.t⟩
def Point.originalDims (q:Point):Fin 7→ℕ:=NativeGeneralPoint.dims q.root.M (q.root.k+1) q.root.u q.root.p q.root.C q.t.val.val

theorem Point.original_field_0:Prints Point.source (fun q=>tally (q.originalDims 0)):=
  (Point.parent_field 0).congr (fun q=>congrArg tally
    (show q.root.parent.params 0=q.originalDims 0 from rfl))

theorem Point.original_field_1:Prints Point.source (fun q=>tally (q.originalDims 1)):=
  (Point.parent_field 1).congr (fun q=>congrArg tally
    (show q.root.parent.params 1=q.originalDims 1 from rfl))

theorem Point.original_field_2:Prints Point.source (fun q=>tally (q.originalDims 2)):=
  (Point.parent_field 2).congr (fun q=>congrArg tally
    (show q.root.parent.params 2=q.originalDims 2 from rfl))

theorem Point.original_field_3:Prints Point.source (fun q=>tally (q.originalDims 3)):=
  (Point.parent_field 3).congr (fun q=>congrArg tally
    (show q.root.parent.params 3=q.originalDims 3 from rfl))

theorem Point.original_field_4:Prints Point.source (fun q=>tally (q.originalDims 4)):=
  (Point.parent_field 5).congr (fun q=>congrArg tally
    (show q.root.parent.params 5=q.originalDims 4 from rfl))

theorem Point.original_field_5:Prints Point.source (fun q=>tally (q.originalDims 5)):=
  (Point.parent_field 6).congr (fun q=>congrArg tally
    (show q.root.parent.params 6=q.originalDims 5 from rfl))

theorem Point.original_field_6:Prints Point.source (fun q=>tally (q.originalDims 6)):=
  (snd_ (fun q:Point=>q.root.source) (fun q=>tally q.t.val.val)).congr
    (fun q=>congrArg tally (show q.t.val.val=q.originalDims 6 from rfl))

theorem Point.original_fields (j:Fin 7):Prints Point.source (fun q=>tally (q.originalDims j)):=by
  fin_cases j
  · exact Point.original_field_0
  · exact Point.original_field_1
  · exact Point.original_field_2
  · exact Point.original_field_3
  · exact Point.original_field_4
  · exact Point.original_field_5
  · exact Point.original_field_6

theorem Point.geometry_file:Prints Point.source (fun q=>q.geometry.input):=by
  have framed:=frame Point.source (by decide:7≤252) Point.originalDims (fun _=>[])
    Point.original_fields (constant _ [])
  apply framed.congr
  intro q
  unfold Point.geometry NativeGeneralPoint.Request.input Point.originalDims rawSource
  rfl

theorem Point.header_file:Prints Point.source Point.header:=by
  have printed:=Point.geometry_file.then_ (NativeGeneralPoint.Request.printed.reindex Point.geometry)
  apply printed.congr
  intro q
  dsimp only [Function.comp_def]
  unfold NativeGeneralPoint.Request.result Point.geometry Point.header Point.v rawSource
  rfl

theorem Point.field (j:Fin 11):Prints Point.source (fun q=>tally (q.v j)):=by
  have head:Prints Point.source (fun q=>rawSource (by decide:11≤252) q.v []):=
    Point.header_file.congr (fun q=>by unfold Point.header;rfl)
  exact head.then_ (rawTerm (by decide:11≤252) Point.v (fun _=>[]) (.var j))

theorem Point.zero_file:Prints Point.source (fun q=>q.zero.source):=by
  unfold NativeDfsActive.Probe.Data.source
  apply tuple_written Point.source (fun q=>q.zero.v)
  intro j
  fin_cases j
  · exact (Point.root_field 0).congr (fun q=>congrArg tally (show q.root.params 0=q.zero.v 0 from rfl))
  · exact (Point.field 10).congr (fun q=>congrArg tally (show q.v 10=q.zero.v 1 from rfl))
  · exact (Point.root_field 1).congr (fun q=>congrArg tally (show q.root.params 1=q.zero.v 2 from rfl))
  · exact (constant Point.source (tally 0)).congr (fun q=>congrArg tally (show 0=q.zero.v 3 from rfl))

theorem Point.seed:Prints Point.source (fun q=>q.zero.before):=
  Point.zero_file.then_ (NativeDfsActive.Probe.prepared.reindex Point.zero)

theorem Point.extension:Prints Point.source (fun q=>tally q.data_.n):=
  Point.zero_file.then_ (NativeDfsActive.Probe.field_n.reindex Point.zero)

theorem Point.payload:Prints Point.source (fun q=>q.data_.payload):=by
  apply (Point.switch_file.append Point.seed).congr
  intro q
  rfl

theorem Point.context:Prints Point.source (fun q=>q.data_.context_):=
  (Point.field 10).both ((Point.root_field 1).both (Point.extension.both ((Point.root_field 2).both
    ((Point.parent_field 1).both ((snd_ (fun q:Point=>q.root.source) (fun q=>tally q.t.val.val)).both Point.payload)))))

theorem Point.probes_field:Prints Point.source (fun q=>tally q.root.N):=by
  let ns:=fun q:Point=>(![q.root.M,q.root.L]:Fin 2→ℕ)
  have fields (j:Fin 2):Prints Point.source (fun q=>tally (ns q j)):=by
    fin_cases j
    · exact (Point.parent_field 0).congr
        (fun q=>congrArg tally (show q.root.parent.params 0=ns q 0 from rfl))
    · exact (Point.parent_field 1).congr
        (fun q=>congrArg tally (show q.root.parent.params 1=ns q 1 from rfl))
  have value:=term Point.source (by decide:2≤252) ns fields
    (((Term.var 0).times (((Term.constant 2).times (.var 1)).minus (.constant 1))).plus (.constant 1))
  apply value.congr
  intro q
  congr 1
  change (Term.times _ _).eval (ns q)+1=q.root.N
  rw [Term.times_value]
  change q.root.M*((Term.times _ _).eval (ns q)-1)+1=q.root.N
  rw [Term.times_value]
  rfl

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Point.context
#print axioms Paper7.NativeBarrierRecovery.Point.probes_field
