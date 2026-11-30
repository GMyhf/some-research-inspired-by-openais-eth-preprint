import Paper7.RegionDemandScalarEntry
/-! The shared stack gives the actual signed root word back to D2. A
one-tensor instance uses its original graph and the standard signed CRT
printer. This also handles noncanonical signed zero or padded magnitudes. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Scalar
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open NativeDfsNetwork.Directory.Creation NativeDfsLeaf
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Bundle where
  row:Row
  archived:Word

def Bundle.source (z:Bundle):Word:=pair z.row.state z.archived
def Bundle.request (z:Bundle):Word:=Batch.Measured.bare (container z.row.region.budget z.row.region.graph z.archived)

theorem request_file:Prints Bundle.source Bundle.request:=by
  let rd:=copy Bundle.source
  let raw:Prints Bundle.source (fun z=>pair z.row.region.graph.raw z.archived):=
    (rd.first.then_ (Row.region_file.reindex Bundle.row)).second.first.both rd.second
  have field_ (i:Fin 6):Prints Bundle.source (fun z=>tally (z.row.region.params i)):=
    rd.first.then_ ((Row.field i).reindex Bundle.row)
  apply Files.frame Bundle.source (by decide:5≤252)
    (fun z=>Batch.Measured.params_ (container z.row.region.budget z.row.region.graph z.archived)) _ _ raw
  intro i;fin_cases i
  · exact field_ 1
  · exact field_ 3
  · exact field_ 4
  · exact field_ 5
  · exact raw.length_

structure Return where
  s:Scalar.Task
  cell:Cell s.q.row.region
  height:cell.value.natAbs≤2^s.q.row.region.budget

def Return.value (r:Return):Word:=localValue r.s.site r.cell
def Return.bundle (r:Return):Bundle:=⟨r.s.q.row,r.value⟩
def Return.src (r:Return):Word:=Suspend.bound r.s.q.file r.value

theorem actual_request:Computes Return.src (Bundle.request∘Return.bundle):=by
  have body:Prints Return.src (fun r=>pair (true::r.s.q.file) r.value):=dropOne (fun _:Return=>true) _
  have q:Prints Return.src (fun r=>r.s.q.file):=body.first.then_ (dropOne (fun _:Return=>true) _)
  have row:=q.computes.then_ (prepared.reindex (fun r:Return=>r.s.q))
  exact (row.both body.second.computes).then_ (request_file.computes.reindex Return.bundle)

theorem visit_words (r:Return) (p:ℕ) (prime:p.Prime) (σ:Fin r.s.q.row.region.graph.E→Bool) (i:Fin (r.s.q.row.region.graph.V+r.s.q.row.region.graph.H)):
    let j:=visit ⟨r.s.q.row.region.graph,p,r.value⟩ r.cell.negative r.cell.magnitude prime σ i
    Leaf.oldRequest j=pair r.value port0 ∧ Leaf.signed j=r.value:=by
  let z:SourceGraph.Task:=⟨r.s.q.row.region.graph,p,r.value⟩
  let j:=visit z r.cell.negative r.cell.magnitude prime σ i
  have order:i=r.s.site.index:=same σ i
  have spins:j.spins=[]:=by
    have h:j.spins.length≤r.s.q.row.region.graph.E:=port_length ⟨(problem z (entries r.cell.negative r.cell.magnitude)).geom,σ,i⟩
    rw [r.s.shape.edges] at h;exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have port:Leaf.ports j=port0:=by
    change pair (CircuitEncoding.Code.field (originWidth (z.g.V+z.g.H) z.g.E) i.val) j.spins=_
    rw [spins,order]
    change pair (CircuitEncoding.Code.field (originWidth (r.s.q.row.region.graph.V+r.s.q.row.region.graph.H) r.s.q.row.region.graph.E) 0) []=_
    rw [r.s.shape.vertices,r.s.shape.edges];rfl
  refine ⟨congrArg (pair r.value) port,?_⟩
  change r.cell.negative i j.spins::r.cell.magnitude i j.spins=
    r.cell.negative r.s.site.index r.s.site.spins::r.cell.magnitude r.s.site.index r.s.site.spins
  rw [spins,order,no_spins r.s.site r.s.shape.edges]

theorem completed:Computes Return.src (fun r=>r.cell.file):=by
  let get:=((copy (fun p:Word×Word=>pair p.1 p.2)).first).computes
  obtain ⟨L,l,B,b,read_⟩:=get
  obtain ⟨Y,y,G,g,c,C,_,d2⟩:=signed_clock timed_roots L l
  obtain ⟨Z,o,K,k,pre⟩:=feed actual_request Y y
  obtain ⟨Q,iq,rawSize⟩:=actual_request.size_bound
  let local_:=fun n:ℕ=>B*(2*n+port0.length+2)^b
  let main:=fun n:ℕ=>G*(Q*(n+1)^iq+n+1)^g
  let front:=fun n:ℕ=>K*(n+1)^k
  have poly:PolyBound (fun n=>front n+1+main n*(1+local_ n)+main n+c*local_ n):=by
    dsimp only [local_,main,front]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,?_⟩;intro r
  let n:=r.src.length;let fee:=B*((pair r.value port0).length+1)^b
  let data:=r.bundle.request;let own:=G*(data.length+r.value.length+1)^g
  have bound:r.value.length≤n:=by
    change r.value.length≤(true::pair (true::r.s.q.file) r.value).length
    simp only [List.length_cons,Product.pair_size];omega
  have small:fee≤local_ n:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;rw [Product.pair_size];omega
  have mainCost:own≤main n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (rawSize r) bound) 1) g)
  have each (p:ℕ) (prime:p.Prime):OriginalEntries ⟨r.s.q.row.region.graph,p,r.value⟩ r.cell.negative r.cell.magnitude prime L l r.value.length fee fee:=by
    intro σ i;obtain ⟨first,last⟩:=visit_words r p prime σ i
    change (Leaf.signed _).length≤_ ∧ ∃t≤fee,FileCall.Returns L l (Fields.word (Leaf.oldRequest _)) (Fields.word (Leaf.signed _)) t fee
    rw [first,last];exact ⟨le_rfl,read_ (r.value,port0)⟩
  obtain ⟨t,ht,ret⟩:=d2 r.s.q.row.region.budget r.s.q.row.region.graph r.value
    r.cell.negative r.cell.magnitude r.value.length fee fee r.height (fun p _ prime _=>each p prime)
  have rate:CircuitBlocks.fee r.s.q.row.region.graph.E (degree r.s.q.row.region.graph)=0:=by simp [CircuitBlocks.fee,r.s.shape.edges]
  rw [rate,mul_zero,Real.rpow_zero,mul_one] at ht
  have tn:t≤own*(1+fee):=by exact_mod_cast ht
  obtain ⟨u,hu,go⟩:=pre r r.cell.file t (own+c*fee) ret
  have clock:own*(1+fee)≤main n*(1+local_ n):=Nat.mul_le_mul mainCost (Nat.add_le_add_left small 1)
  have mem:=Nat.mul_le_mul_left c small
  have cost:front n+1+main n*(1+local_ n)+main n+c*local_ n≤A*(n+1)^e:=pay n
  change u≤front n+1+t at hu
  refine ⟨u,show u≤A*(n+1)^e by omega,space_mono go ?_⟩
  change max (front n) (own+c*fee)≤A*(n+1)^e;omega

theorem back_device:∃R:Routine,∃A e:ℕ,∀r:Return,let P:=A*(r.src.length+1)^e
    ∃t≤P,R.takes r.src (Event.complete r.cell.file).code t P:=by
  have whole:=completed.then_ (((copy (fun r:Return=>r.cell.file)).tag true).computes)
  obtain ⟨R,o,A,e,exec⟩:=whole;exact ⟨⟨R,o⟩,A,e,exec⟩

end Paper7.RegionHierarchy.Deployment.Demand.Scalar
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Scalar.back_device
