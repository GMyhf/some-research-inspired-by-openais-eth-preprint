import Paper7.NormalBarrierQuotientStreamRun
import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsFileForward
import Paper7.NativeDfsFileOperations

/-! A fixed ordinary machine sends an arbitrarily long file to a
dedicated tape using bounded local state. Previously emitted bits
are charged once, including the final output-head rewind. -/
noncomputable section
namespace Paper7.UniformStream
open NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery.Collection.Stream
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Live {α:Type} (num:α→ℕ):=Σp,Fin (num p)
def previous {α:Type} (bit:α→ℕ→Bool) (p:α):ℕ→Bool | 0=>false | j+1=>bit p j
def file {α:Type} (num:α→ℕ) (bit:α→ℕ→Bool) (p:α):=bytes (num p) (previous bit p)

theorem emit {α:Type} (src:α→Word) (num:α→ℕ) (state:α→ℕ→Word) (bit:α→ℕ→Bool)
    (positive:∀p,0<num p) (init:Prints src (fun p=>state p 0))
    (next_:Prints (fun a:Live num=>state a.1 a.2.val)
      (fun a=>bit a.1 a.2.val::decide (a.2.val+1=num a.1)::state a.1 (a.2.val+1)))
    (H h:ℕ) (small:∀p j,j≤num p→(state p j).length≤H*((src p).length+1)^h):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p,let P:=num p*(A*((src p).length+1)^e)
      ∃t≤P,FileCall.Returns D o (Fields.word (src p)) (Fields.word (file num bit p)) t P:=by
  let box:=fun p=>payload (num p) (previous bit p) (state p)
  let input:=fun a:Live num=>true::box a.1 a.2.val
  let workerOutput:=fun a:Live num=>true::box a.1 (a.2.val+1)
  have job:Prints input workerOutput:=by
    let pbit:=fun a:Live num=>previous bit a.1 a.2.val
    let flag:=fun a:Live num=>decide (a.2.val=num a.1)
    let st:=fun a:Live num=>state a.1 a.2.val
    have raw:Prints input st:=((dropOne (fun _:Live num=>true) (fun a=>box a.1 a.2.val)).then_
      (dropOne pbit (fun a=>flag a::st a))).then_ (dropOne flag st)
    exact (raw.then_ next_).tag true
  have initial:Prints src (fun p=>Exchange.Controller.source true (box p 0)):=by
    have raw:Prints src (fun p=>true::box p 0):=((constant src [true,false,false]).append init).congr (by
      intro p;simp only [box,payload,previous,Nat.ne_of_lt (positive p),decide_false,List.cons_append,List.nil_append])
    exact (raw.then_ (substitute _ (fun b=>[true,b]))).append (constant _ [false])
  obtain ⟨J,j,B,b,local_⟩:=job.computes
  let host:=NormalBarrier.QuotientRecovery.Collection.Stream.decider J j
  let port:=NormalBarrier.QuotientRecovery.Collection.Stream.export_ J j
  obtain ⟨D,o,C,c,first⟩:=Files.forward initial host port
  let L:=fun n:ℕ=>H*(n+1)^h+2
  let base:=fun n:ℕ=>B*(L n+2)^b
  let bill:=fun n:ℕ=>C*(n+1)^c+1+(116*(L n+1)+28*base n+10)+3
  have bounded:PolyBound bill:=by
    dsimp only [bill,L,base]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,poly⟩:=bounded
  refine ⟨D,o,A,e,?_⟩;intro p
  let n:=(src p).length;let N:=num p;let P:=N*(A*(n+1)^e)
  have pos:0<N:=positive p
  have room (v:ℕ) (lt_:v≤N):(box p v).length≤L n:=by
    have h:=small p v lt_
    simp only [box,payload,List.length_cons,L,n];omega
  have one (v:ℕ) (lt_:v<N):∃t≤base n,FileCall.Returns J j (Fields.word (true::box p v))
      (Fields.word (true::box p (v+1))) t (base n):=by
    let a:Live num:=⟨p,⟨v,lt_⟩⟩
    obtain ⟨t,ht,run_⟩:=local_ a
    have fee:B*((input a).length+1)^b≤base n:=by
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      change (box p v).length+1+1≤L n+2
      have bound:=room v lt_.le;omega
    exact ⟨t,ht.trans fee,space_mono run_ fee⟩
  let W:=N*(116*(L n+1)+28*base n+10)+N+2
  obtain ⟨t,ht,m⟩:=run_all J j N (L n) (base n) (base n) (previous bit p) (state p) pos room one
  obtain ⟨u,hu,ret⟩:=first p (Fields.word (file num bit p)) t W m
  have charged:C*(n+1)^c+1+W≤P:=by
    calc C*(n+1)^c+1+W≤N*(C*(n+1)^c+1)+N*(116*(L n+1)+28*base n+10)+N*3:=by
           have z:=Nat.le_mul_of_pos_left (C*(n+1)^c+1) pos
           dsimp only [W];omega
         _=N*bill n:=by unfold bill;ring
         _≤P:=Nat.mul_le_mul_left _ (poly n)
  change t≤W at ht
  change u≤C*(n+1)^c+1+t at hu
  exact ⟨u,by change u≤P;omega,space_mono ret (by change max (C*(n+1)^c) W≤P;omega)⟩

end Paper7.UniformStream
#print axioms Paper7.UniformStream.emit
