import Paper7.WilliamsCertificateMedia
import Paper7.NativeDfsFileBounds

namespace Paper7.WilliamsCertificate.Batch
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation CountCompiler
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Storage ReductionLanguages WordSimulation.MultiTape CircuitEncoding
def size_ (q:Batch):ℕ:=q.x.length+q.v.length
theorem fileSmall:Small size_ (fun q=>q.file.length):=by
  refine ⟨3,1,?_⟩;intro q
  simp only [file,disk,medium,suffix_,List.length_append,List.length_cons,List.length_reverse,NativeDfsLeaf.Product.pair_size,
    List.length_nil,Nat.add_zero,size_,pow_one];omega

structure Compiler (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (f:Word→Word) where
  V:ReductionLanguages.Verifier
  D:Decider
  o:Fin D.k
  K:ℕ
  e:ℕ
  deploy:∀q:Batch,
    let I:=q.instance_ A pos f;let w:=I.h+I.d
    let C:=ExactWidth.instance_ V (CircuitLanguages.Fields.word I.source) w
    let cost:=K*(q.size_+1)^e
    Decoder.At D o (CircuitLanguages.Fields.word q.file) (CircuitLanguages.Fields.word (Code.write C)) cost ∧
      (Code.write C).length≤cost ∧
      ((¬∃y:Fin w→Bool,C.eval y=true)↔Valid (CircuitLanguages.Fields.word I.x) (I.history p))

theorem compiler (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (f:Word→Word) (reader:Computes (id:Word→Word) f):
    Nonempty (Compiler p A pos f):=by
  obtain ⟨V,D,o,B,g,mk⟩:=WilliamsTableau.original p
  have prep:=request_file A pos f reader;obtain ⟨P,j,F,l,write⟩:=prep
  let I:=instance_ A pos f
  have raw:Small size_ (fun q=>(I q).source.length):=
    fileSmall.written (NativeValueOracle.Capped.totalize (inputSource A pos f reader))
  have w:Small size_ (fun q=>(I q).h+(I q).d):=by
    have a:Small size_ (fun q=>(I q).exponent):=by
      refine ⟨A,1,?_⟩;intro q;rw [pow_one]
      exact Nat.mul_le_mul_left A (Nat.add_le_add_right (Nat.le_add_right q.x.length q.v.length) 1)
    exact (a.add (Small.const _ 1)).add (a.add (Small.const _ 2))
  have inner:Small size_ (fun q=>B*((I q).source.length+((I q).h+(I q).d)+2)^g):=
    ((raw.add w).add (Small.const _ 1)).polynomial B g
  have outer:=((fileSmall.polynomial F l).add (Small.const _ 1)).add inner
  obtain ⟨K,e,bound⟩:=outer
  refine ⟨⟨V,call P j D,slot j o,K,e,?_⟩⟩;intro q
  obtain ⟨t,cap,stop,head,data,_⟩:=write q
  let x:=CircuitLanguages.Fields.word (I q).source;let W:=(I q).h+(I q).d
  have written:Decoder.At P j (CircuitLanguages.Fields.word q.file) (ExactWidth.request x W) (F*(q.file.length+1)^l):=by
    refine ⟨t,cap,stop,head,?_⟩
    rw [show ExactWidth.request x W=CircuitLanguages.Fields.word (request A pos f q) from (CircuitLanguages.Fields.word_bits _).symm]
    exact data
  obtain ⟨second,limit,sem⟩:=mk (I q)
  obtain ⟨u,hu,halt⟩:=Decoder.thenAt written second
  have pay:=bound q
  exact ⟨⟨u,hu.trans pay,halt⟩,limit.trans ((Nat.le_add_left ..).trans pay),sem⟩
end Paper7.WilliamsCertificate.Batch
#print axioms Paper7.WilliamsCertificate.Batch.compiler
