import Paper7.NativePowerTest

namespace Paper7.NativePowerFreeMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (dst:Term h):Term h:=dst.plus (.constant 1)
def count (L:Term h):Term h:=L.minus (.constant 2)
def body (w L n dst:Term h):Family (h+1):=
  .seq (NativePowerTest.program w.up L.up ((Term.var (Fin.last h)).plus (.constant 2)) n.up (work dst.up))
    (gateTemplate dst.up (NativePowerTest.resultAt w.up L.up (work dst.up)) dst.up (fun a b=>a && !b))
def steps (w L n dst:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w L n dst).rows (extend v i))
def program (w L n dst:Term h):Family h:=
  .seq (gateTemplate (.constant 0) (.constant 0) dst (fun _ _=>true)) (.each (count L) (body w L n dst))

theorem iterated (w L n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (width:L.eval v*L.eval v+1≤w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v) (nfit:N<2^w.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N [])
    (initial:m (dst.eval v)=true) (j:ℕ) (within:j≤L.eval v-2):
    let out:=rows 0 m (steps w L n dst v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=decide (∀i<j,(NativeAKS.rootSearch N (i+2) (L.eval v) 0)^(i+2)≠N):=by
  induction j with
  | zero=>
    simp only [steps,List.range_zero,List.flatMap_nil,rows,not_lt_zero',IsEmpty.forall_iff,implies_true,decide_true]
    exact ⟨trivial,initial⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (steps w L n dst v j)
    have nnow:view now (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
      (below_view m now (dst.eval v) _ _ previous.1 nf).trans nn
    have run_:=NativePowerTest.tested w.up L.up ((Term.var (Fin.last h)).plus (.constant 2)) n.up
      (work dst.up) (extend v j) now
    repeat rw [Term.lifted] at run_
    simp only [work,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ N width (by omega) (by omega) nfit nnow
    let mid:=rows 0 now ((NativePowerTest.program w.up L.up ((Term.var (Fin.last h)).plus (.constant 2))
      n.up (work dst.up)).rows (extend v j))
    have acc:mid (dst.eval v)=now (dst.eval v):=hit.1 _ (by omega)
    have prev:now (dst.eval v)=decide (∀i<j,(NativeAKS.rootSearch N (i+2) (L.eval v) 0)^(i+2)≠N):=previous.2
    have bit:mid ((NativePowerTest.resultAt w.up L.up (work dst.up)).eval (extend v j))=
      decide ((NativeAKS.rootSearch N (j+2) (L.eval v) 0)^(j+2)=N):=hit.2
    have split:steps w L n dst v (j+1)=steps w L n dst v j++(body w L n dst).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    simp only [body,Family.rows,rows_append,gateTemplate,Term.lifted,rows]
    constructor
    · intro i hi
      change writeRow 0 mid (gate (dst.eval v) ((NativePowerTest.resultAt w.up L.up (work dst.up)).eval (extend v j))
        (dst.eval v) (fun a b=>a && !b)) i=m i
      rw [gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
      exact (hit.1 i (by omega)).trans (previous.1 i hi)
    · change writeRow 0 mid (gate (dst.eval v) ((NativePowerTest.resultAt w.up L.up (work dst.up)).eval (extend v j))
        (dst.eval v) (fun a b=>a && !b)) (dst.eval v)=_
      rw [gate_value,if_pos rfl,acc,prev,bit]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_true_eq,decide_eq_false_iff_not]
      constructor
      · rintro ⟨before,last⟩ i hi
        by_cases eq_:i=j
        · exact eq_ ▸ last
        · exact before i (by omega)
      · intro all_
        exact ⟨fun i hi=>all_ i (by omega),all_ j (by omega)⟩

end Paper7.NativePowerFreeMachine
#print axioms Paper7.NativePowerFreeMachine.iterated
