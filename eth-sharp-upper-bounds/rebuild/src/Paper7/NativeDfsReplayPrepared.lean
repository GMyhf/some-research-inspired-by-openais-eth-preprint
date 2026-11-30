import Paper7.NativeDfsReplayFile
import Paper7.NativeGraphVertexFile

/-! An arbitrary upstream printer may run on the original source.
Its observable marked output length bounds the unary event counts.
This preserves additive polynomial space before an exponential replay. -/
namespace Paper7.NativeDfsReplayExport
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitBlocks CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical

def preparedPrice (W:Term k) (A i K d:ℕ):Fee:=
  let b:=Fee.add .input (BlockEntry.termFee A i)
  .add (.mul (.fixed 2) (BlockEntry.termFee A i)) (.add (.mul (.fixed 8) b)
    (.add (.mul (.fixed 3) (b.subst (NativeFamilyBounds.termFee W))) (.add (b.subst (BlockEntry.termFee K d)) (.fixed 16))))

theorem prepared (F:Family k) (a W:Term k) (D:Decider) (o:Fin D.k) (f:Input→Input) (A i:ℕ)
    (prep:PrintsWithin D o f (fun n=>A*(n+1)^i)):
    ∃C e:ℕ,∀(x:Input) (v:Fin k→ℕ) (xs:List Bool) (p:ℕ),
    f x=Fields.word (Relay.binary (BlockEntry.request ((Request.base k).eval v) ((Request.number k).eval v) xs)) →
    let m:=memory xs;let old:=Walsh.Replay.iterateRows (F.rows v) m;let space:=C*(x.1+1)^e
    let out:=view (old (p+1)) (a.eval v) (W.eval v)
    m 0=false → (∀j<p,old (j+1) 0=false) → old (p+1) 0=true →
      ∃t,t≤(p+2)*space ∧ Saved F a W D o x t space out:=by
  obtain ⟨K,d,body⟩:=counted F a W
  obtain ⟨C,e,poly⟩:=(preparedPrice W A i K d).polynomial
  refine ⟨C,e,?_⟩;intro x v xs p formed m old space out ini again stop
  let N:=x.1;let n:=N+A*(N+1)^i;let P:=(preparedPrice W A i K d).eval N;let l:=(NativeFamilyBounds.termFee W).eval n
  let B:=(Request.base k).eval v;let c:=(Request.number k).eval v;let h:=W.eval v
  let E:=engine F a W;let s:=K*(n+1)^d;let es:=BlockEntry.request B c xs
  let J:=Relay.Chain.boot E o (D.initial x);let M:=Relay.Chain.machine E D.machine o;let dst:=Relay.Chain.output E D.k
  have le_: (f x).1≤n:=Decoder.size (prep x)
  rw [formed] at le_;change (Relay.binary es).length≤n at le_
  rw [Relay.size] at le_
  have len:es.length=B+(c+xs.length):=by simp only [es,BlockEntry.request,List.length_append,List.length_replicate,List.length_map]
  rw [len] at le_
  have bound:B+c+xs.length≤n:=by omega
  have small (j:Fin k):v j≤n:=(Request.small v j).le.trans (show B≤n by omega)
  have width_:h≤l:=NativeFamilyBounds.term_bound W v n small
  obtain ⟨b,print_,stopped,home,file_⟩:=prep x
  have bytes (z j):(run D.machine (D.initial x) b).tape o z j=Relativized.RawWriter.sourceCell (Fields.word (Relay.binary es)) z j:=
    (file_ z j).trans (congrArg (fun q=>Relativized.RawWriter.sourceCell q z j) formed)
  obtain ⟨u,fee,count⟩:=body v n (by change B≤n;omega) (by change c≤n;omega) xs p ini again stop
  obtain ⟨dimensions,data_⟩:=BlockEntry.requested B c xs
  have core:Walsh.Stream.CountRun E (Relay.Loader.requested es) (memory (Relay.payload es)) u s 1 (h+1+h) (Walsh.Exported.word out):=by
    rw [show Relay.Loader.requested es=_ from dimensions,show Relay.payload es=xs from data_];exact count
  obtain ⟨t,clock,answer⟩:=Relay.Chain.physical E D.machine (D.initial x) o es b u s 1 (h+1+h) (Walsh.Exported.word out)
    (fun _=>rfl) stopped home bytes core
  have zero:∀j,J.head j=0:=by
    intro j;change ((Relay.Chain.send E o).lookup j).elim 0 (D.initial x).head=0
    cases (Relay.Chain.send E o).lookup j <;>rfl
  have length_:out.length=h:=view_length ..
  have raw_:Relay.Loader.Answer M J dst 0 t (b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s))))
      1 (out.length+1+out.length) (Walsh.Exported.word out):=by rw [length_];exact answer
  obtain ⟨total,sum_,complete⟩:=EntryExtract.joined dst 0 M J t _ out zero raw_
  have cost_:Relay.Loader.cost es=4*(B+c+xs.length)+2:=by
    simp only [Relay.Loader.cost,es,BlockEntry.request,List.length_append,List.length_replicate,List.length_map,Nat.add_assoc]
  have seen:b≤A*(N+1)^i:=print_
  have s_:P=2*(A*(N+1)^i)+(8*n+(3*l+(s+16))):=by simp only [P,preparedPrice,Fee.eval,Fee.eval_subst,BlockEntry.fee_value];rfl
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
#print axioms Paper7.NativeDfsReplayExport.prepared
