import Paper7.WordMemoryPublicProcessorExecution
import Paper7.WordMemoryPublicSortAuxiliary

/-! At each original clock index the unrolled processor's pins are the
literal posted pins retained in the physical archive. The input packing
therefore has one original auxiliary bit for each packed word position. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open Arithmetic GateClauses Bitonic
namespace ProcessorTrace

theorem cpu_pin (c : Processor s b B) (z : Frame s b B) (n : ℕ) (i : Fin n) (p : SourcePin b B):
    (cpu c n).run (traceInput z.1 (replies c z n)) (.inr (.inl (i,p)))=
      (stage c).run (stageInput (frame c z i.val).1 (answer c (frame c z i.val))) (.inr (.inl p)):=by
  induction n generalizing z with
  | zero=>exact i.elim0
  | succ n ih=>
    let x:=traceInput z.1 (replies c z (n+1))
    let head:=(stage c).run (stageInput z.1 (answer c z))
    let m:=Sum.elim x head
    let arg:=traceInput (step_ c z).1 (replies c (step_ c z) n)
    have route:x ∘ headPins s B n=stageInput z.1 (answer c z):=by funext j;cases j <;>rfl
    have sub:m ∘ tailPins s b B n=arg:=by funext j;cases j <;>rfl
    change (cpu c (n+1)).run x _=_
    rw [cpu,Block.run_thread,Block.run_reindex,route]
    change ((((cpu c n).reindex (tailPins s b B n)).thread (collect s b B n)).run m) _=_
    rw [Block.run_thread,Block.run_reindex,sub]
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih (step_ c z) j

theorem pins_of_original (c : Processor s b B) (x : State s) (n : ℕ):
    (fun z:Fin n × SourcePin b B=>(cpu c n).run (traceInput x (trueReplies c n x)) (.inr (.inl z)))=
      fun z=>postedPins c x z.1.val z.2:=by
  have route:replies c (x,fun _=>0) n=trueReplies c n x:=
    List.ofFn_inj.mp ((replies_exact c (x,fun _=>0) n).trans (true_list c n x).symm)
  rw [←route]
  funext z;exact cpu_pin c (x,fun _=>0) n z.1 z.2

end ProcessorTrace
namespace Packing

theorem input_aux {b B q k : ℕ} (r : Fin (slots k)) (j : Fin (PackedLog.width b B k))
    (v : Fin q × SourcePin b B → Bool):
    values (inputGate r j) v=[(inputGate r j).run v ()]:=by
  unfold inputGate
  repeat' split
  all_goals rfl

theorem packed_aux {b B q k : ℕ} (v : Fin q × SourcePin b B → Bool):
    values (inputBlock b B q k) v=
      (List.ofFn (fun i:Fin (slots k)=>List.ofFn (fun j:Fin (PackedLog.width b B k)=>
        stimulus k (PackedLog.width b B k) (sourceRows k (actions v)) (i,j)))).flatten:=by
  rw [inputBlock,bank_values]
  congr 1;congr 1;funext i
  rw [vector_values]
  simp only [input_aux,inputGate_run,Static.singleton_bank]

end Packing
end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.pins_of_original
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.packed_aux
