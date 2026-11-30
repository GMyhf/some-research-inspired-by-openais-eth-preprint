import Paper7.WilliamsTableauRawCompiler
import Paper7.WilliamsCertificateClock
import Paper7.NativeValueCountAddresses

noncomputable section
namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau MainUniform MainUniform.Numbers
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Word:=Files.Word
theorem read_guess:∃f:Word→Word,Computes (id:Word→Word) f ∧ ∀a b,f (Files.pair a b)=a:=by
  obtain ⟨D,o,F,A,e,run_,law⟩:=fst_ (Prod.fst:Word×Word→Word) Prod.snd
  let f:=fun w:Word=>CircuitLanguages.Fields.bits (F (CircuitLanguages.Fields.word w))
  have printer:Prints (id:Word→Word) f:=⟨D,o,F,A,e,run_,fun w=>(CircuitLanguages.Fields.word_bits _).symm⟩
  refine ⟨f,printer.computes,?_⟩;intro a b
  have h:=law (a,b);change F (CircuitLanguages.Fields.word (Files.pair a b))=CircuitLanguages.Fields.word a at h
  exact (congrArg CircuitLanguages.Fields.bits h).trans (CircuitLanguages.Fields.bits_word a)
def suffix_ (x:Word):Word:=(Files.pair x []).reverse
def disk (x v:Word):Word:=medium (suffix_ x) v
def mark (x:Word) (n:ℕ):Word:=disk x (tally n)
theorem reversed (x v:Word):(disk x v).reverse=Files.pair x (false::v.reverse):=by
  simp [disk,medium,suffix_,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
structure Batch where
  x:Word
  v:Word
namespace Batch
def file (a:Batch):Word:=disk a.x a.v
theorem parts_:Computes file (fun a=>Files.pair a.x (false::a.v.reverse)):=
  (WilliamsTableau.Fields.rev (copy file).computes).congr (fun a=>reversed a.x a.v)
theorem parsed:Computes file x ∧ Computes file v:=by
  refine ⟨parts_.first,?_⟩
  have rev:Computes file (fun a=>a.v.reverse):=parts_.second.then_ ((dropOne (fun _:Batch=>false) (fun a=>a.v.reverse)).computes)
  exact (WilliamsTableau.Fields.rev rev).congr (fun a=>List.reverse_reverse _)
def instance_ (A:ℕ) (pos:0<A) (f:Word→Word) (q:Batch):Instance:=
  ⟨A*(q.x.length+1),q.x,f q.v,by
    apply (Nat.le_succ _).trans (Nat.lt_two_pow_self.le.trans _)
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    exact Nat.le_mul_of_pos_left _ pos⟩
theorem inputSource (A:ℕ) (pos:0<A) (f:Word→Word) (reader:Computes (id:Word→Word) f):
    Computes file (Instance.source∘instance_ A pos f):=by
  have n:N file (fun q=>q.x.length):=(NativeValueOracle.Capped.totalize parsed.1).length_.computes
  have a:=mul (const file A) (plus n (const file 1))
  exact a.both (parsed.1.both (parsed.2.then_ (reader.reindex v)))
def request (A:ℕ) (pos:0<A) (f:Word→Word) (q:Batch):Word:=
  let I:=instance_ A pos f q
  CircuitLanguages.Fields.bits (CountCompiler.ExactWidth.request (CircuitLanguages.Fields.word I.source) (I.h+I.d))
theorem request_file (A:ℕ) (pos:0<A) (f:Word→Word) (reader:Computes (id:Word→Word) f):
    Computes file (request A pos f):=by
  have data:=inputSource A pos f reader
  have width:=plus (Access.hSize data) (Access.dSize data)
  have tag:Computes file (fun q=>CircuitLanguages.Fields.natField ((instance_ A pos f q).h+(instance_ A pos f q).d)):=
    (NativeValueOracle.numbered (NativeValueOracle.Capped.totalize width)).computes
  apply (tag.append data).congr;intro q
  simp only [request,CountCompiler.ExactWidth.request,CircuitLanguages.Fields.bits_word,Function.comp_apply]
end Batch
theorem packet (f:Word→Word) (c:Word) (law:∀a b,f (Files.pair a b)=a)
    (N:ℕ) (fit:2*c.length+1≤N):∃u:Fin N→Bool,f (List.ofFn u)=c:=by
  let w:=Files.pair c (List.replicate (N-(2*c.length+1)) false)
  have len:w.length=N:=by simp only [w,NativeDfsLeaf.Product.pair_size,List.length_replicate];omega
  refine ⟨fun i=>w.get (i.cast len.symm),?_⟩
  have eq_:List.ofFn (fun i:Fin N=>w.get (i.cast len.symm))=w:=by
    apply List.ext_getElem (by rw [List.length_ofFn,len]);intro i hi _;rw [List.getElem_ofFn];rfl
  rw [eq_];exact law _ _
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.Batch.request_file
#print axioms Paper7.WilliamsCertificate.packet
