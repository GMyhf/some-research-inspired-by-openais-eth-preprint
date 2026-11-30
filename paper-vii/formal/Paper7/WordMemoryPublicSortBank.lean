import Paper7.WordMemoryPublicSortExecution

/-! Place the same actual sorting program above an arbitrary preserved
processor prefix. Its auxiliary output, final word bank and protected
prefix all refer to the one execution of that generated source. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
open Arithmetic Bitonic PublicTrace GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter

def inBank (n w base tmp : Term k):Source k:=sortSource n w.up.up base.up.up tmp.up.up

theorem bank_plan (n w base tmp : Term k) (v : Fin k → ℕ):
    (inBank n w base tmp).chunks v=(trace (sort (depth (n.eval v))) 0).flatMap
      (number ![w.eval v,base.eval v,tmp.eval v]):=by
  let d:=depth (n.eval v)
  let v':=extend (extend v (slots d)) d
  have q:Parameters.params (args w.up.up base.up.up tmp.up.up) v'=![w.eval v,base.eval v,tmp.eval v]:=by
    funext i;fin_cases i <;>simp [Parameters.params,args,v',Term.lifted]
  change (trace (sort d) 0).flatMap (number (Parameters.params _ v'))=_
  rw [q]

theorem bank_sorted (n w base tmp : Term k) (v : Fin k → ℕ)
    (x : ℕ → Fin (2^(w.eval v))) (m : ℤ → Bool)
    (room:base.eval v+slots (depth (n.eval v))*w.eval v ≤ tmp.eval v)
    (input:Stored (w.eval v) (base.eval v) (slots (depth (n.eval v))) m x):
    let d:=depth (n.eval v)
    let P:=sort d
    let A:=result ((inBank n w base tmp).chunks v) m
    A.2=GateClauses.values (P.block (w.eval v)) (stimulus d (w.eval v) x) ∧
    Stored (w.eval v) (base.eval v) (slots d) A.1 (P.run x) ∧ ∀i:ℕ,i<base.eval v → A.1 i=m i:=by
  let d:=depth (n.eval v);let P:=sort d
  obtain ⟨out,data,kept⟩:=full_trace (w.eval v) (base.eval v) (slots d) (tmp.eval v) room (trace P 0)
    (trace_legal P 0 (slots d) (by simp)) x m input
  have original:=original_witness P 0 x x (fun _ _=>by simp)
  have semantic:=interpreted P 0 x x (fun _ _=>by simp)
  rw [bank_plan]
  refine ⟨out.trans original.symm,?_,kept⟩
  intro i hi j
  have at_i:PublicTrace.execute (trace P 0) x i=P.run x i:=by simpa only [Nat.zero_add] using semantic.1 i hi
  exact (data i hi j).trans (congrArg (fun z=>bits (BitVec.ofFin z) j) at_i)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events.bank_sorted
