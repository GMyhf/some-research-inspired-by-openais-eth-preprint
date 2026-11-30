import Paper7.CircuitBlocksD2EnvelopeRead

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open Emit

def readCap (n:Term k):Term k:=(n.plus n).plus (.constant 1)
def incoming:Term 1:=.var 0
def consume (n:Term k):Plan k:=
  let a:Term k:=.constant 0;let s:=suffix a
  triple n a (interval s (n.up.up.up.minus s))

theorem bare_stream (p:Plan 1):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
      ∀xs:List Bool,Fields.bits (f (Fields.word xs))=text_ (xs.length+1) (memory xs) (xs.length+xs.length+1) p (fun _=>xs.length):=by
  obtain ⟨D,a,f,C,e,run_,write⟩:=plain_plan .empty p (succT incoming) (readCap incoming)
  refine ⟨D,a,f,C,e,run_,?_⟩;intro xs
  have actual:=write (Fields.word xs) (show 0<xs.length+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at actual;exact actual

theorem consumed (B n v:ℕ) (xs:List Bool):
    let raw:=envelope B n v xs;let N:=raw.length
    text_ (N+1) (memory raw) (N+N+1) (consume incoming) (fun _=>N)=xs:=by
  let raw:=envelope B n v xs;let N:=raw.length;let z:=fun _:Fin 1=>N;let a:Term 1:=.constant 0;let e:=extend (extend (extend z B) n) v
  let base:=(B+1)+(n+1)+(v+1)
  have length_:N=base+xs.length:=by simp [N,raw,base,envelope,ResidueSegments.unary_length];omega
  have stored:view (memory raw) 0 N=raw:=memory_view _
  have read_:=group_value incoming a (interval (suffix a) (incoming.up.up.up.minus (suffix a))) z (memory raw) (N+N+1) (N+1) B n v xs stored
    (by change 0+N≤N;omega) le_rfl (by change N+N<N+N+1;omega)
  have start:(suffix a).eval e=base:=by rw [suffix_value];change 0+(B+1)+(n+1)+(v+1)=base;omega
  have len:(incoming.up.up.up.minus (suffix a)).eval e=xs.length:=by
    change incoming.up.up.up.eval e-(suffix a).eval e=_
    rw [Term.lifted,Term.lifted,Term.lifted,start];change N-base=xs.length;omega
  have whole: view (memory raw) base xs.length=xs:=by
    have h:=(envelope_parts _ 0 B n v xs stored).2.2.2
    simpa only [Nat.zero_add] using h
  have got:=interval_ (suffix a) (incoming.up.up.up.minus (suffix a)) (N+1) e (memory raw) (N+N+1)
    (by rw [len];omega) (by rw [start,len];omega)
  rw [start,len,whole] at got;exact read_.trans got

theorem payload_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(B n v:ℕ) (xs:List Bool),f (Fields.word (envelope B n v xs))=Fields.word xs:=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=bare_stream (consume incoming)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro B n v xs
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word ((write _).trans (consumed B n v xs)))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.payload_file

