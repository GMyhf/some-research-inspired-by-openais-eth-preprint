import Paper7.WordMemoryPublicWitnessFront
import Paper7.WordMemoryPublicWitnessTail
import Paper7.WordMemoryPublicWitnessNumbering

/-! A single fixed source, with one unary public clock, generates every
record for the original unique B13a witness and carries the data through
all phases. The raw initial register file is its only private input. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
open Arithmetic Bitonic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter

def generator (c : Processor s b B):Source 1:=
  combine (front c) (according clock1 (tail c))

theorem raw_bytes (c : Processor s b B) (n : ℕ) (m : ℤ → Bool):
    let x:=ProcessorTrace.wordAt (n:=s) m 0
    (result ((generator c).chunks (fun _=>n)) m).2=bytes c n x:=by
  let v:Fin 1 → ℕ:=fun _=>n
  let x:=ProcessorTrace.wordAt (n:=s) m 0
  let F:=result ((front c).chunks v) m
  have env:extend (extend v (slots (depth n))) (depth n)=geometry n:=by funext i;fin_cases i <;>rfl
  have next_:(according clock1 (tail c)).chunks v=(tail c).chunks (geometry n):=by
    change (tail c).chunks (extend (extend v (slots (depth n))) (depth n))=_
    rw [env]
  obtain ⟨stream,archive,regs⟩:=front_done c n m
  have rest:=tail_done c n x F.1 archive regs
  have full:=true_gates c x n
  change (result ((front c).chunks v++(according clock1 (tail c)).chunks v) m).2=_
  rw [next_,joined]
  change F.2++(result ((tail c).chunks (geometry n)) F.1).2=_
  rw [stream,rest,canonical]
  change _=((List.ofFn x++ProcessorTrace.replyBits c n x)++GateClauses.values (witnessCircuit c n) (sourceInput c x n))++_
  rw [full];simp only [List.append_assoc];rfl

theorem external_word (x : State s):ProcessorTrace.wordAt (Flat.external x) 0=x:=by
  funext i
  change Flat.external x (0+i.val:ℕ)=_
  rw [Nat.zero_add,Flat.external_at]

def PrintsWitness (P : Source 1) (c : Processor s b B):Prop:=
  ∃C e : ℕ,∀(n : ℕ) (x : State s),∃t,t ≤ C*(n+1)^e ∧
    let S:=run P.machine (P.boot (fun _=>n) (Flat.external x)) t
    S.head P.output=Reply.width c n ∧
    (∀a:Var c n,S.tape P.output (numbering c n a).val 0=(full c n).run x a) ∧
    DefinitionalCNF.Holds (relation c n) (fun a=>S.tape P.output (numbering c n a).val 0) ∧
    P.machine.table.get (code (read S))=none

theorem printed (P : Source 1) (c : Processor s b B)
    (source:∀n x,(result (P.chunks (fun _=>n)) (Flat.external x)).2=bytes c n x):PrintsWitness P c:=by
  obtain ⟨C,e,hardware⟩:=P.physical
  refine ⟨C,e,?_⟩;intro n x
  let v:Fin 1 → ℕ:=fun _=>n
  let A:=result (P.chunks v) (Flat.external x)
  obtain ⟨t,cost,_,head,out,stop⟩:=hardware v n (fun _=>le_rfl) (Flat.external x)
  have bytes_:A.2=bytes c n x:=source n x
  have len:A.2.length=Reply.width c n:=(congrArg List.length bytes_).trans (bytes_length c n x)
  let S:=run P.machine (P.boot v (Flat.external x)) t
  have bits_ (a:Var c n):S.tape P.output (numbering c n a).val 0=(full c n).run x a:=by
    let i:Fin A.2.length:=⟨(numbering c n a).val,by rw [len];exact (numbering c n a).isLt⟩
    have bit:=out i
    have original:=List.getElem_of_eq bytes_ i.isLt
    exact bit.trans (original.trans (bytes_at c n x a))
  refine ⟨t,cost,head.trans (congrArg Nat.cast len),bits_,?_,stop⟩
  exact (funext bits_) ▸ full_holds c n x

theorem ordinary_witness (c : Processor s b B):PrintsWitness (generator c) c:=
  printed (generator c) c (fun n x=>by simpa only [external_word] using raw_bytes c n (Flat.external x))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness.ordinary_witness
