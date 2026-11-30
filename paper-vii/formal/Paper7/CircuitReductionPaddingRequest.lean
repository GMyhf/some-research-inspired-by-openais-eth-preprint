import Paper7.CircuitReductionPaddingSource

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
open CircuitBlocks.Boundary CircuitBlocks.Boundary.Monomial.Batch NativeBinary NativePhysicalSlots.Stream
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open ReductionLanguages Emit

def copyParts (N h m:Term k):Plan k:=
  let boundary:=afterPair h;let tail:=boundary.plus (succT m)
  .seq (interval (.constant 0) boundary) (interval tail (N.minus tail))
def stripMiddle (N:Term k):Plan k:=bindUnary N (.constant 0)
  (bindUnary N.up (afterPair index) (copyParts N.up.up index.up index))

theorem copied (m:ℕ) (ys:List Bool):
    let raw:=Fields.natField m++(Fields.unary m++ys);let N:=raw.length
    text_ (N+1) (memory raw) (N+N+1) (stripMiddle incoming) (fun _=>N)=Fields.natField m++ys:=by
  let h:=Fields.width m;let a:=Fields.natField m;let rest:=Fields.unary m++ys;let raw:=a++rest
  let N:=raw.length;let z:=fun _:Fin 1=>N;let v:=extend z h;let v':=extend v m;let p:=a.length
  have headlen:p=2*h+1:=Fields.field_size _
  have size:N=p+(m+1+ys.length):=by simp only [N,raw,rest,p,List.length_append,ResidueSegments.unary_length]
  have seg:=view_split (memory raw) 0 a rest (memory_view raw)
  rw [Nat.zero_add] at seg
  have h1:=view_split (memory raw) 0 (Fields.unary h) (CircuitEncoding.Code.field h m) seg.1
  have hm:=view_split (memory raw) p (Fields.unary m) ys seg.2
  rw [ResidueSegments.unary_length] at h1 hm
  have av:(afterPair (index:Term 2)).eval v=p:=by change index.eval v+index.eval v+1=p;rw [index_value];omega
  have a':(afterPair (index:Term 2).up).eval v'=p:=by change index.up.eval v'+index.up.eval v'+1=p;rw [Term.lifted,index_value];omega
  have t':((afterPair (index:Term 2).up).plus (succT index)).eval v'=p+(m+1):=by
    change (afterPair (index:Term 2).up).eval v'+(index.eval v'+1)=_;rw [a',index_value]
  let at_:=((afterPair (index:Term 2).up).plus (succT index));let n':=incoming.up.up.minus at_
  have len:n'.eval v'=ys.length:=by
    change incoming.up.up.eval v'-at_.eval v'=ys.length;rw [Term.lifted,Term.lifted,show at_.eval v'=p+(m+1) from t'];change N-(p+(m+1))=ys.length;omega
  have one_:=unary_bind incoming (.constant 0) (bindUnary incoming.up (afterPair index) (copyParts incoming.up.up index.up index)) z (memory raw)
    (N+N+1) (N+1) h h1.1 (by change h≤N;omega) le_rfl (by change 0+N<N+N+1;omega)
  have two_:=unary_bind incoming.up (afterPair index) (copyParts incoming.up.up index.up index) v (memory raw)
    (N+N+1) (N+1) m (av ▸ hm.1) (by rw [Term.lifted];change m≤N;omega) (by rw [Term.lifted];rfl)
    (by rw [av,Term.lifted];change p+N<N+N+1;omega)
  have front:=interval_ (.constant 0) (afterPair (index:Term 2).up) (N+1) v' (memory raw) (N+N+1)
    (by rw [a'];omega) (by rw [a'];change 0+p≤N+N+1;omega)
  have end_:=interval_ at_ n' (N+1) v' (memory raw) (N+N+1) (by rw [len];omega) (by rw [t',len];omega)
  rw [a'] at front
  change text_ _ _ _ _ _=view (memory raw) 0 a.length at front
  rw [seg.1] at front
  rw [t',len,hm.2] at end_
  exact one_.trans (two_.trans (by change text_ _ _ _ (.seq _ _) _=_;rw [text_,front,end_]))

theorem clean_header:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(m:ℕ) (ys:List Bool),f (Fields.word (Fields.natField m++(Fields.unary m++ys)))=request (Fields.word ys) m:=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=bare_stream (stripMiddle incoming)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro m ys
  have bytes:Fields.bits (request (Fields.word ys) m)=Fields.natField m++ys:=by simp [request,Fields.bits_word]
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (((write _).trans (copied m ys)).trans bytes.symm)).trans (Fields.word_bits _))

theorem formed:∃D:Decider,∃o:Fin D.k,∃K d:ℕ,∀(m:ℕ) (ys:List Bool),
    let x:=Fields.word (Fields.unary m++ys)
    Decoder.At D o x (request (Fields.word ys) m) (K*(x.1+1)^d):=by
  obtain ⟨A,i,make⟩:=ListedHeader.packed
  obtain ⟨E,b,g,C,e,run_,clean⟩:=clean_header
  have poly:PolyBound (fun n=>A*(n+1)^i+1+C*(n+A*(n+1)^i+1)^e):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,d,cap⟩:=poly
  refine ⟨call ListedHeader.machine ListedHeader.out E,slot ListedHeader.out b,K,d,?_⟩;intro m ys
  let x:=Fields.word (Fields.unary m++ys);let y:=Fields.word (Fields.natField m++(Fields.unary m++ys))
  have step:=make m ys;dsimp only at step;rw [Fields.bits_word] at step
  have after:Decoder.At E b y (request (Fields.word ys) m) (C*(y.1+1)^e):=by rw [←clean];exact run_ y
  obtain ⟨t,lt,ok⟩:=Decoder.thenAt step after
  have room:y.1≤x.1+A*(x.1+1)^i:=Decoder.size step
  have bound:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right room 1) e)
  refine ⟨t,?_,ok⟩
  exact lt.trans ((Nat.add_le_add_left bound _).trans (cap x.1))

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPadding.formed

