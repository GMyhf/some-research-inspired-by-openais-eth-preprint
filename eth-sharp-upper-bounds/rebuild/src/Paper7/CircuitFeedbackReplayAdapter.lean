import Paper7.NativeDfsReplayFile
import Paper7.CircuitLanguageDecoderSession

namespace Paper7.CircuitBlocks.Feedback.Search
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry
open QuadraticVerifier.RankReduction.Physical

/-- A charged ordinary front end may build the replay request on its own
standard output. All-time space is independent of the number of rounds. -/
theorem after_print (pre:List Bool) (F:Family k) (L a W:Term k):
    ∃C d:ℕ,∀(D:Decider) (o:Fin D.k) (x:Input) (v:Fin k→ℕ) (xs:List Bool) (N p:ℕ),
    (∀j,v j≤N) → xs.length=L.eval v →
    let B:=(NativeDfsReplayExport.Request.base k).eval v;let c:=(NativeDfsReplayExport.Request.number k).eval v
    let es:=BlockEntry.request B c (pre++xs)
    Decoder.At D o x (Fields.word (Relay.binary es)) N →
    let m:=memory (pre++xs);let old:=Walsh.Replay.iterateRows (F.rows v) m;let space:=C*(N+1)^d
    m 0=false → (∀j<p,old (j+1) 0=false) → old (p+1) 0=true →
    ∃t,t≤(p+2)*space ∧ NativeDfsReplayExport.Saved F a W D o x t space (view (old (p+1)) (a.eval v) (W.eval v)):=by
  obtain ⟨K,d,worker⟩:=NativeDfsReplayExport.counted F a W
  obtain ⟨C,e,poly⟩:=(NativeDfsReplayExport.price pre L W 1 1 K d).polynomial
  refine ⟨C,e,?_⟩;intro D o x v xs N p fits len B c es printed m old space clear more done_
  let n:=(NativeFamilyBounds.termFee (NativeDfsReplayExport.capacity pre L W)).eval N
  let z:=W.eval v;let E:=NativeDfsReplayExport.engine F a W;let s:=K*(n+1)^d
  let J:=Relay.Chain.boot E o (D.initial x);let M:=Relay.Chain.machine E D.machine o;let dst:=Relay.Chain.output E D.k
  let out:=view (old (p+1)) (a.eval v) z
  have bound:=NativeFamilyBounds.term_bound (NativeDfsReplayExport.capacity pre L W) v N fits
  change B+c+(L.eval v+(z+pre.length))≤n at bound
  obtain ⟨b,early,stopped,home,data_⟩:=printed
  obtain ⟨u,fee,count⟩:=worker v n (by change B≤n;omega) (by change c≤n;omega) (pre++xs) p clear more done_
  obtain ⟨dimensions,source_⟩:=BlockEntry.requested B c (pre++xs)
  have pay:Walsh.Stream.CountRun E (Relay.Loader.requested es) (memory (Relay.payload es)) u s 1 (z+1+z) (Walsh.Exported.word out):=by
    rw [show Relay.Loader.requested es=_ from dimensions,show Relay.payload es=_ from source_];exact count
  obtain ⟨t,clock,answer⟩:=Relay.Chain.physical E D.machine (D.initial x) o es b u s 1 (z+1+z) (Walsh.Exported.word out)
    (fun _=>rfl) stopped home data_ pay
  have zero:∀j,J.head j=0:=by
    intro j;change ((Relay.Chain.send E o).lookup j).elim 0 (D.initial x).head=0
    cases (Relay.Chain.send E o).lookup j <;>rfl
  have width_:out.length=z:=view_length ..
  have full:Relay.Loader.Answer M J dst 0 t (b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s))))
      1 (out.length+1+out.length) (Walsh.Exported.word out):=by rw [width_];exact answer
  obtain ⟨t',limit,field⟩:=EntryExtract.joined dst 0 M J t _ out zero full
  have cost:Relay.Loader.cost es=4*(B+c+(pre.length+xs.length))+2:=by
    simp only [Relay.Loader.cost,es,BlockEntry.request,List.length_append,List.length_replicate,List.length_map,Nat.add_assoc]
  let price:=(NativeDfsReplayExport.price pre L W 1 1 K d).eval N
  have eq:price=2*(N+1)+(12*n+(s+16)):=by simp only [price,NativeDfsReplayExport.price,Fee.eval,Fee.eval_subst,BlockEntry.fee_value,one_mul,pow_one];rfl
  have rawSpace:b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s)))+(3*out.length+4)≤price:=by rw [cost,width_,eq];omega
  let others:=b+1+(Relay.Loader.cost es+1)+(1+(3*out.length+4))
  have rawTime:others+s≤price:=by dsimp only [others];rw [cost,width_,eq];omega
  have paid:t'≤(p+2)*(others+s):=by
    rw [Nat.mul_add];change u≤(p+2)*s at fee
    change t'≤t+1+(3*out.length+4) at limit
    change t≤b+1+(Relay.Loader.cost es+1+u) at clock
    have init:t'≤others+u:=by dsimp only [others];omega
    exact init.trans (Nat.add_le_add (Nat.le_mul_of_pos_left others (by omega)) fee)
  refine ⟨t',paid.trans (Nat.mul_le_mul_left _ (rawTime.trans (poly N))),?_⟩
  obtain ⟨every,halt,end_,bits⟩:=field
  refine ⟨?_,halt,end_,bits⟩
  intro j hj q;have h:=every j hj q
  have wide:((b+1+(b+(Relay.Loader.cost es+1+(Relay.Loader.cost es+s)))+(3*out.length+4):ℕ):ℤ)≤(space:ℤ):=by exact_mod_cast rawSpace.trans (poly N)
  exact ⟨(neg_le_neg wide).trans h.1,h.2.trans wide⟩

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.after_print

