import Paper7.CircuitBlocksD2EnvelopeReturn
import Paper7.CircuitLanguageDecoderTape

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open Emit

def metadataPlan:=prefixPlan ((.var 4):Term 6) (.var 5) (.constant 1) skip_
def metadataTick:Term 6:=((Term.var 4).plus (.var 5)).plus (.constant 2)

theorem metadata_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(M l r q:ℕ) (xs:List Bool),f (source M l r q xs)=Fields.word (envelope (M+1) (1+(l+r)*(q-2)) 1 []):=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=NativePhysicalSlots.Stream.physical (by decide:6≤252) .empty metadataPlan metadataTick (.constant 0)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro M l r q xs
  let z:=numbers M l r q;let p:=M+1;let ell:=1+(l+r)*(q-2);let U:=metadataTick.eval z
  have size:U=p+ell+2:=rfl
  have wp:((Term.var 4):Term 6).eval z=p:=rfl
  have el:((Term.var 5):Term 6).eval z=ell:=rfl
  have plus:(Term.constant 1:Term 6).eval z=1:=rfl
  have bytes:=write z xs (by change 0<p+ell+2;omega)
  change Fields.bits (f (source M l r q xs))=text_ U (memory xs) 0 (prefixPlan _ _ _ skip_) z at bytes
  rw [prefixPlan,text_,text_,text_,marks_value _ _ _ _ _ (by rw [wp];omega),marks_value _ _ _ _ _ (by rw [el];omega),
    marks_value _ _ _ _ _ (by rw [plus];omega),wp,el,plus,skipped] at bytes
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word bytes)

def trim (n:Term k):Plan k:=bindUnary n (.constant 0)
  (interval (succT index) (n.up.minus (succT index)))

theorem strip_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀x y:List Bool,f (Fields.word (Tagged.pairWord x y))=Fields.word (x++y):=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=bare_stream (trim incoming)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro x y
  let raw:=Tagged.pairWord x y;let N:=raw.length;let R:=x.length;let z:=fun _:Fin 1=>N;let h:=extend z R
  have sz:N=R+1+(x++y).length:=by simp only [N,R,raw,Tagged.pairWord,List.length_append,ResidueSegments.unary_length]
  have known:=view_split (memory raw) 0 (Fields.unary R) (x++y) (memory_view raw)
  rw [ResidueSegments.unary_length,Nat.zero_add] at known
  have header:=unary_bind incoming (.constant 0) (interval (succT index) (incoming.up.minus (succT index))) z (memory raw)
    (N+N+1) (N+1) R known.1 (by change R≤N;omega) le_rfl (by change 0+N<N+N+1;omega)
  have start:(succT (index:Term 2)).eval h=R+1:=congrArg (·+1) (index_value z R)
  have len:(incoming.up.minus (succT index)).eval h=(x++y).length:=by
    change incoming.up.eval h-(succT index).eval h=_;rw [Term.lifted,start];change N-(R+1)=_;omega
  have data_:=interval_ (succT index) (incoming.up.minus (succT index)) (N+1) h (memory raw) (N+N+1)
    (by rw [len];omega) (by rw [start,len];omega)
  rw [start,len,known.2] at data_
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word ((write raw).trans (header.trans data_)))

theorem retained_request:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(M l r q:ℕ) (xs:List Bool),let x:=source M l r q xs
      f x=Fields.word (envelope (M+1) (1+(l+r)*(q-2)) 1 (Fields.bits x)):=by
  obtain ⟨D,a,f,A,i,print_,initial_⟩:=metadata_file
  let P:=fun n=>A*(n+1)^i;let B:=fun n=>n+P n
  have bound:∀x,(f x).1≤B x.1:=fun x=>Decoder.size (print_ x)
  have doubled:=PairMedia.packed D a f P B print_ bound
  have ppoly:PolyBound P:=PolyBound.mul (PolyBound.constant _) (PolyBound.pow (PolyBound.add PolyBound.identity (PolyBound.constant _)) _)
  obtain ⟨H,j,fee⟩:=PairMedia.polynomial ppoly (PolyBound.add PolyBound.identity ppoly)
  have both_:PrintsWithin (PairMedia.pack D a) (PairMedia.port D a) (PairMedia.combined f) (fun n=>H*(n+1)^j):=by
    intro x;obtain ⟨t,lt,rest⟩:=doubled x;exact ⟨t,lt.trans (fee x.1),rest⟩
  obtain ⟨G,b,g,J,s,next_,cut⟩:=strip_file
  obtain ⟨K,e,steps⟩:=PermissionExposedPairFilter.compose_poly both_ next_
  refine ⟨_,_,_,K,e,steps,?_⟩;intro M l r q xs
  let x:=source M l r q xs;let ell:=1+(l+r)*(q-2)
  change g (Fields.word (Tagged.pairWord (Fields.bits (f x)) (Fields.bits x)))=_
  rw [show f x=Fields.word (envelope (M+1) ell 1 []) from initial_ M l r q xs,Fields.bits_word,cut]
  simp [envelope,List.append_assoc,x,ell]

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.retained_request

