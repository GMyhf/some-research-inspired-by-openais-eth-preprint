import Paper7.MainUniformCnfValue

/-! Compose the original CNF reader, deterministic OR and copy passes,
scope generator, all quotient scans and the addressed DAG writer by
actual ordinary tape callbacks, preserving each intermediate cost. -/
noncomputable section
namespace Paper7.MainUniform.CnfSource
open ScheduledLeaf ClausePrefix MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers
open NativeDfsActive.Storage NativeValueOracle.Capped WorkTape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem framed {A:Type} (f:A→Word) (l:List A) (M:ℕ) (lim:∀x∈l,(f x).length≤M):
    (Records.serial (l.map f)).length≤l.length*(2*M+1):=by
  induction l with
  | nil=>simp [Records.serial]
  | cons x l ih=>
    have ly:=lim x List.mem_cons_self
    have rem:=ih (fun u h=>lim u (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,Records.cons,NativeDfsLeaf.Product.pair_size,List.length_cons,Nat.add_mul,Nat.one_mul];omega

namespace Input
def extent (p:Input):ℕ:=p.n+p.c+p.k
theorem fileSize:Small extent (fun p=>p.file.length):=by
  have fields (i:Fin 3):Small extent (fun p=>p.dims i):=by
    apply (Small.same extent).of_le;intro p;fin_cases i
    · change p.n≤p.n+p.c+p.k;omega
    · change p.c≤p.n+p.c+p.k;omega
    · change p.k≤p.n+p.c+p.k;omega
  have n:Small extent Input.n:=fields 0
  have k:Small extent Input.k:=fields 2
  have c:Small extent Input.c:=fields 1
  have lit (p:Input) (v:Fin p.n×Bool):(Raw.signed v).length≤2*p.n+2:=by
    simp only [Raw.signed,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons,List.length_nil];have h:=v.1.isLt;omega
  let cost:=fun p:Input=>2*p.k+p.k*(2*(2*p.n+2)+1)+1
  have bound (p:Input) (r) (h:r∈p.formula):(clause r).length≤cost p:=by
    have size:=p.width r h
    have rows:=framed Raw.signed r _ (fun x _=>lit p x)
    have scale:=Nat.mul_le_mul_right (2*(2*p.n+2)+1) size
    unfold cost clause;rw [NativeDfsLeaf.Product.pair_size];simp only [tally,List.length_replicate];omega
  have cell:Small extent cost:=(((Small.const _ 2).mul k).add (k.mul (((Small.const _ 2).mul (((Small.const _ 2).mul n).add (Small.const _ 2))).add (Small.const _ 1)))).add (Small.const _ 1)
  have clauses:Small extent (fun p=>(Records.serial (p.formula.map clause)).length):=by
    apply (c.mul (((Small.const _ 2).mul cell).add (Small.const _ 1))).of_le;intro p;exact framed _ _ _ (bound p)
  have mask:Small extent (fun p=>(List.ofFn p.marked).length):=by simpa only [List.length_ofFn] using n
  exact (Small.tuple fields).pair (clauses.pair mask)

def charged (p:Input):ℕ:=p.file.length+MainSparse.work p.physical.V
def large (p:Input) (ok:Ready p.physical.V):Large:=⟨p.physical,ok⟩
end Input

structure Task extends Input where
  ok : Ready toInput.physical.V
namespace Task
def g (p:Task):Large:=p.toInput.large p.ok
def pay (p:Task):ℕ:=p.charged
def src (p:Task):Word:=p.file
def output (p:Task):Word:=p.g.leaf.output
theorem fee (p:Task):p.src.length≤p.pay:=Nat.le_add_right ..
theorem transported:Priced pay src output:=by
  have source_:Computes src (Large.source∘g):=Input.physicalFile.reindex toInput
  have small:Small pay (fun p=>p.src.length):=(Small.same pay).of_le fee
  have intermediate:=small.written (totalize source_)
  have shape:Small pay (Large.scale∘g):=intermediate.add ((Small.same pay).of_le (fun p=>Nat.le_add_left ..))
  exact after (accounted source_ fee) (ScheduledLeaf.rescale shape (on_ Large.compiler g))
theorem value {T:Type} [CommRing T] [Algebra ℚ T] (p:Task) (w bank:ℕ→T):
    Dag.run p.g.leaf.W w 0 p.g.leaf.program bank (p.g.leaf.program.length-1)=p.polynomial w:=
  (p.g.leaf.result w bank p.g.degree_room).trans ((p.g.value w).trans (p.costs w))
def Correct (p:Task):Prop:=Dag.readRows p.g.leaf.B p.g.leaf.W p.g.leaf.program.length p.g.leaf.body=some (p.g.leaf.program,[]) ∧
    Dag.Checked p.g.leaf.B p.g.leaf.W (p.n*2) 0 p.g.leaf.program ∧
    ∀(T:Type) [CommRing T] [Algebra ℚ T] (w bank:ℕ→T),Dag.run p.g.leaf.W w 0 p.g.leaf.program bank (p.g.leaf.program.length-1)=p.polynomial w
theorem correct (p:Task):p.Correct:=⟨p.g.leaf.printed,p.g.leaf.rows_fit,fun _ _ _=>p.value⟩
theorem clock:∃D:Decider,∃o:Fin D.k,∃a d:ℕ,∀p:Task,let b:=a*(p.pay+1)^d
    ∃t≤b,FileCall.Returns D o (Fields.word p.src) (Fields.word p.output) t b ∧ p.g.leaf.program.length≤b ∧ p.Correct:=by
  obtain ⟨D,o,C,i,run⟩:=transported;obtain ⟨H,j,printed⟩:=size transported fee
  have poly:PolyBound (fun n=>C*(n+1)^i+H*(n+1)^j):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨a,d,tot⟩:=poly;refine ⟨D,o,a,d,?_⟩;intro p;obtain ⟨t,ht,yes⟩:=run p
  have h:C*(p.pay+1)^i≤a*(p.pay+1)^d:=(Nat.le_add_right ..).trans (tot p.pay)
  have byte:H*(p.pay+1)^j≤a*(p.pay+1)^d:=(Nat.le_add_left ..).trans (tot p.pay)
  exact ⟨t,ht.trans h,space_mono yes h,p.g.leaf.gate_bound.trans ((printed p).trans byte),p.correct⟩
end Task
end Paper7.MainUniform.CnfSource
#print axioms Paper7.MainUniform.CnfSource.Task.clock
#print axioms Paper7.MainUniform.CnfSource.Task.value
