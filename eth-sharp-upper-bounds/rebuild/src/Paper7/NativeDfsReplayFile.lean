import Paper7.NativeDfsReplayCounted
import Paper7.NativeDfsReplayFramedRequest
import Paper7.CircuitBlocksLocalExtractJoined
import Paper7.CircuitBlocksLocalOriginal

/-! A replay subroutine on a bare standard binary source. Polynomial
space is charged at all intermediate times, independently of how
many rounds the data trigger. The output is a genuine marked binary
file on a distinct tape with stationary head at the origin. -/
namespace Paper7.NativeDfsReplayExport
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitBlocks CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical

def capacity (seedBits:List Bool) (L W:Term k):Term k:=((Request.base k).plus (Request.number k)).plus (L.plus (W.plus (.constant seedBits.length)))
def price (seedBits:List Bool) (L W:Term k) (A i K d:ℕ):Fee:=
  let b:=NativeFamilyBounds.termFee (capacity seedBits L W)
  .add (.mul (.fixed 2) (BlockEntry.termFee A i))
    (.add (.mul (.fixed 12) b) (.add (b.subst (BlockEntry.termFee K d)) (.fixed 16)))

def Saved (F:Family k) (a W:Term k) (D:Decider) (o:Fin D.k) (x:Input) (t space:ℕ) (bits:List Bool):Prop:=
  let E:=engine F a W;let M:=Relay.Chain.machine E D.machine o;let I:=Relay.Chain.boot E o (D.initial x)
  EntryExtract.File (Relay.Chain.output E D.k) 0 M I t space bits

theorem standard (hk:k≤252) (seedBits:List Bool) (F:Family k) (L a W:Term k):
    ∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀(v:Fin k→ℕ) (xs:List Bool) (p:ℕ),xs.length=L.eval v→
    let m:=memory (seedBits++xs);let old:=Walsh.Replay.iterateRows (F.rows v) m;let x:=RawFamily.binarySource hk v xs
    let space:=C*(x.1+1)^e;let out:=view (old (p+1)) (a.eval v) (W.eval v)
    m 0=false→(∀j<p,old (j+1) 0=false) → old (p+1) 0=true→
      ∃t,t≤(p+2)*space ∧ Saved F a W D o x t space out:=by
  obtain ⟨D,o,f,A,i,prep,request⟩:=Request.framed_printed hk seedBits L
  obtain ⟨K,d,body⟩:=counted F a W
  obtain ⟨C,e,poly⟩:=(price seedBits L W A i K d).polynomial
  refine ⟨D,o,C,e,?_⟩;intro v xs p len m old x space out ini again stop
  let N:=x.1;let P:=(price seedBits L W A i K d).eval N;let n:=(NativeFamilyBounds.termFee (capacity seedBits L W)).eval N
  let B:=(Request.base k).eval v;let c:=(Request.number k).eval v;let h:=W.eval v
  let E:=engine F a W;let s:=K*(n+1)^d;let es:=BlockEntry.request B c (seedBits++xs)
  let J:=Relay.Chain.boot E o (D.initial x);let M:=Relay.Chain.machine E D.machine o;let dst:=Relay.Chain.output E D.k
  have size_:(RawFamily.file v xs).length≤N:=by change _≤(RawFamily.file v xs).length*8;omega
  have bound:=NativeFamilyBounds.term_bound (capacity seedBits L W) v N (fun j=>(RawFamily.input_bounds v xs).1 j |>.trans size_)
  change B+c+(L.eval v+(h+seedBits.length))≤n at bound
  have formed:=request v xs len
  obtain ⟨b,print_,stopped,home,file_⟩:=prep x
  have bytes (z l):(run D.machine (D.initial x) b).tape o z l=Relativized.RawWriter.sourceCell (Fields.word (Relay.binary es)) z l:=by
    exact (file_ z l).trans (congrArg (fun q=>Relativized.RawWriter.sourceCell q z l) formed)
  obtain ⟨u,fee,count⟩:=body v n (by change B≤n;omega) (by change c≤n;omega) (seedBits++xs) p ini again stop
  obtain ⟨dimensions,data_⟩:=BlockEntry.requested B c (seedBits++xs)
  have core:Walsh.Stream.CountRun E (Relay.Loader.requested es) (memory (Relay.payload es)) u s 1 (h+1+h) (Walsh.Exported.word out):=by
    rw [show Relay.Loader.requested es=_ from dimensions,show Relay.payload es=seedBits++xs from data_];exact count
  obtain ⟨t,clock,answer⟩:=Relay.Chain.physical E D.machine (D.initial x) o es b u s 1 (h+1+h) (Walsh.Exported.word out)
    (fun _=>rfl) stopped home bytes core
  have zero:∀j,J.head j=0:=by
    intro j;change ((Relay.Chain.send E o).lookup j).elim 0 (D.initial x).head=0
    cases (Relay.Chain.send E o).lookup j <;>rfl
  have length_:out.length=h:=view_length ..
  have raw_:Relay.Loader.Answer M J dst 0 t (b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s))))
      1 (out.length+1+out.length) (Walsh.Exported.word out):=by rw [length_];exact answer
  obtain ⟨total,sum_,complete⟩:=EntryExtract.joined dst 0 M J t _ out zero raw_
  have cost_:Relay.Loader.cost es=4*(B+c+(seedBits.length+xs.length))+2:=by
    simp only [Relay.Loader.cost,es,BlockEntry.request,List.length_append,List.length_replicate,List.length_map,Nat.add_assoc]
  have seen:b≤A*(N+1)^i:=print_
  have s_:P=2*(A*(N+1)^i)+(12*n+(s+16)):=by simp only [P,price,Fee.eval,Fee.eval_subst,BlockEntry.fee_value];rfl
  have endSpace:b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s)))+(3*out.length+4)≤P:=by rw [cost_,length_,s_];omega
  have other:b+1+(Relay.Loader.cost es+1)+(1+(3*out.length+4))+s≤P:=by rw [cost_,length_,s_];omega
  let z:=b+1+(Relay.Loader.cost es+1)+(1+(3*out.length+4))
  have once:z≤(p+2)*z:=Nat.le_mul_of_pos_left _ (by omega)
  have budget:total≤(p+2)*(z+s):=by
    rw [Nat.mul_add];change u≤(p+2)*s at fee
    change total≤t+1+(3*out.length+4) at sum_
    change t≤b+1+(Relay.Loader.cost es+1+u) at clock
    have h_:total≤z+u:=by unfold z;omega
    exact h_.trans (Nat.add_le_add once fee)
  have spaceBound:P≤space:=poly N
  refine ⟨total,budget.trans (Nat.mul_le_mul_left _ (other.trans spaceBound)),?_⟩
  obtain ⟨used,halt,output,contents⟩:=complete
  refine ⟨?_,halt,output,contents⟩
  intro j hj port
  have cap:=used j hj port
  have sz:=endSpace.trans spaceBound
  have wide : ((b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s)))+(3*out.length+4):ℕ):ℤ)≤(space:ℤ):=by exact_mod_cast sz
  exact ⟨(neg_le_neg wide).trans cap.1,cap.2.trans wide⟩

end Paper7.NativeDfsReplayExport
#print axioms Paper7.NativeDfsReplayExport.standard
