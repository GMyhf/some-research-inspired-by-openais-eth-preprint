import Paper7.WordMultiTapeLastPrinter

/-! Both traversals are ordinary finite passes over precisely the same
nonempty byte file. The final statement runs exactly once, with a cost
independent of any intermediate output suppressed on the second pass. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
open Stmt Stmt.Emitter

theorem count_pass {f : X→Stmt Z k} (h : Pass f a xs u b) (s n : ℕ):
    Pass (first f s) (state a.reg s n a.out) xs (u+xs.length) (state b.reg s (n+xs.length) b.out):=by
  induction h generalizing n with
  | nil=>simp only [List.length_nil,Nat.add_zero];exact Pass.nil _
  | @cons x a u b xs v c step _ ih=>
    have one:=Pass.cons (count_step step s n) (ih (n+1))
    have time:u+1+1+(v+xs.length)=u+1+v+(xs.length+1):=by omega
    have regs:n+1+xs.length=n+(xs.length+1):=by omega
    simpa only [List.length_cons,time,regs] using one

theorem terminal_pass {g : X→Stmt Z k} (h : Pass g a xs u b) (P : Printer Z d) (p : Fin d→Fin k)
    (os : List Z) (nonempty : xs≠[]) (limit : ∀i,b.reg (p i)≤N):
    ∃v,v≤u+3*xs.length+P.fee.eval N ∧
      Pass (second g P p) (state a.reg P.scratch xs.length os) xs v
        (state b.reg P.scratch 0 (os++P.text (b.reg ∘ p))):=by
  induction h with
  | nil=>exact (nonempty rfl).elim
  | @cons x a u b xs w c step rest ih=>
    cases xs with
    | nil=>
      cases rest
      obtain ⟨v,price,work⟩:=final_step step P p os limit
      exact ⟨_,by simp only [List.length_cons,List.length_nil] at *;omega,Pass.cons work (Pass.nil _)⟩
    | cons y ys=>
      obtain ⟨v,price,work⟩:=ih (List.cons_ne_nil y ys) limit
      have all:=Pass.cons (inner_step step P p ys.length os) work
      exact ⟨_,by simp only [List.length_cons] at *;omega,all⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall.terminal_pass
