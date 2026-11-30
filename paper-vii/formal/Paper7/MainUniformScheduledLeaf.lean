import Paper7.MainUniformIncidenceOriginal
import Paper7.MainVisitRate

/-! Source-free scheduling of a raw occurrence-three signed formula. The
only variable data are its incidence tables and named original markers.
The global numerical cut depends just on the physical variable count. -/
noncomputable section
namespace Paper7.MainUniform.ScheduledLeaf
open MainSparse MainLayout NativeDfsControl NativeDfsControl.Files Numbers Labels MarkedIncidence
open scoped BigOperators Topology
open Filter

structure Formula where
  V : ℕ
  F : ℕ
  I : ℕ
  m : ℕ
  var : Fin I→Fin V
  fac : Fin I→Fin F
  sign : Fin I→Bool
  pin : Fin V→Bool→Option (Fin m)
  var_degree : ∀v,Fintype.card {i:Fin I // var i=v}≤3
  clauses : ∀f,Fintype.card {i:Fin I // fac i=f}≤3
  cover : V≤I
namespace Formula
def dims (p:Formula):Fin 4→ℕ:=![p.V,p.F,p.I,p.m]
def record (p:Formula) (v:Fin p.V):Word:=pair (entry (p.pin v false)) (entry (p.pin v true))
def payload (p:Formula):Word:=pair (List.ofFn p.sign) (Records.serial (List.ofFn p.record))
def coordinates (p:Formula):Word:=pair (bank p.V p.I (expand (fun i=>(p.var i).val))) (bank p.F p.I (expand (fun i=>(p.fac i).val)))
def file (p:Formula):Word:=pair (tuple p.dims) (pair p.coordinates p.payload)
theorem field_ (j:Fin 4):N file (fun p=>p.dims j):=(copy file).computes.first.then_ (tuple_field _ j).computes
theorem sites (p:Formula):p.I≤3*p.V:=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>p.var_degree v)
  have e: (∑v:Fin p.V,Fintype.card {i:Fin p.I // p.var i=v})=p.I:=by simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv p.var)
  simpa only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm p.V] using h
end Formula

structure Ready (n:ℕ):Prop where
  npos : 0<n
  logpos : 0<(schedule n).L
  loglog : 0<(schedule n).ν
  groups : 0<(schedule n).r
  nodes : 0<(schedule n).Q
  band : 0<(schedule n).R
  interval : (schedule n).lo+((schedule n).R-1)≤(schedule n).Q
  bins : 2*(3+3)*(((schedule n).r*(schedule n).r)^(schedule n).Q)^2≤n
  width : 2*(schedule n).Q*(schedule n).r^2≤n
  tail : let s:=schedule n;3*s.r^2*s.L*binomialTail s.Q s.r s.lo (s.R-1)≤(s.r*s.r)^s.Q

theorem eventual:∀ᶠ n:ℕ in atTop,Ready n:=by
  filter_upwards [MainLayout.eventual_layout_tests 1,MainSparse.clog_atTop.eventually (eventually_ge_atTop 3),Schedule.applicable] with n test loglarge has
  obtain ⟨s,rfl⟩:=has
  have d:=test s.N 3 3 le_rfl (by simpa only [pow_one] using loglarge) (by simpa only [pow_one] using loglarge)
  exact ⟨s.size,s.logarithm,s.loglog,s.groups_,s.nodes,s.band_,d.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2⟩

structure Large extends Formula where
  ready : Ready V
namespace Large
def s (p:Large):MainSparse.Schedule:=schedule p.V
def time (p:Large):Schedule.Leaf:=⟨p.V,p.ready.npos,p.ready.logpos,p.ready.loglog,p.ready.groups,p.ready.nodes,p.ready.band⟩
def c (p:Large):Scope.Bounded:=
  {V:=p.V,F:=p.F,I:=p.I,Q:=p.s.Q,r:=p.s.r,b:=3,w:=3,sites:=p.ready.npos.trans_le p.cover,nodes:=p.ready.nodes,groups:=p.ready.groups,degree_:=by decide,
   var:=p.var,fac:=p.fac,vars_le:=p.var_degree,facs_le:=p.clauses,bins:=by
     simpa only [Label,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using p.ready.bins.trans p.cover
   groups_le:=p.ready.width}
def leaf (p:Large):MarkedIncidence.Source:=⟨p.c,p.m,p.s.lo,p.s.R-1,p.s.q,p.sign,p.pin,p.ready.interval⟩
def source (p:Large):Word:=p.toFormula.file
theorem degree_room (p:Large):p.leaf.c.I*p.leaf.k<p.leaf.c.Q*p.leaf.J:=
  (Nat.mul_le_mul_right _ p.sites).trans_lt (Nat.lt_mul_div_succ (3*p.V*(p.s.R-1)) p.ready.nodes)
theorem arg (j:Fin 4):N source (fun p=>p.dims j):=(Formula.field_ j).reindex Large.toFormula
theorem header:Computes source (MarkedIncidence.Source.input∘leaf):=by
  have n:=arg 0
  have base:Computes source (Schedule.file∘time):=n
  obtain ⟨_,_,r,Q,R,lo,q⟩:=Schedule.parameters
  have r_:=base.then_ (r.reindex time);have Q_:=base.then_ (Q.reindex time)
  have k_:=minus (base.then_ (R.reindex time)) (const source 1)
  have fields:=n.both ((arg 1).both ((arg 2).both (Q_.both (r_.both ((const source 3).both ((const source 3).both (constant source []).computes)))))) 
  have original:Computes source source:=(copy source).computes
  have dims_:= (arg 3).both ((base.then_ (lo.reindex time)).both (k_.both ((base.then_ (q.reindex time)).both (constant source []).computes)))
  exact (fields.both original.second.first).both (dims_.both original.second.second)
end Large
end Paper7.MainUniform.ScheduledLeaf
#print axioms Paper7.MainUniform.ScheduledLeaf.eventual
#print axioms Paper7.MainUniform.ScheduledLeaf.Large.header
