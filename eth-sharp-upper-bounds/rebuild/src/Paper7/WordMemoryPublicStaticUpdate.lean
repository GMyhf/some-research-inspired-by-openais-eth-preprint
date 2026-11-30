import Paper7.WordMemoryPublicStaticStore
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! A compiled fixed transition block reads signed wires from the existing
bank, writes its result back in place through disjoint scratch, and
preserves every other old cell below the scratch boundary. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

def update {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Wire k) (scratch target : Term k):Family k:=
  .seq (compile (store c n pick) p scratch).code
    (NativeBinary.copyTemplate (.constant n) (offset scratch c.gates) target)

theorem changed {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Wire k) (scratch target : Term k) (v : Fin k → ℕ)
    (fit:∀i,(p i).addr.eval v<scratch.eval v) (room:target.eval v+n ≤ scratch.eval v)
    (m : ℤ → Bool):
    let out:=rows 0 m ((update c n pick p scratch target).rows v)
    (∀j:Fin n,out (target.eval v+j.val:ℕ)=c.run (fun i=>sample m ((p i).at_ v)) (pick j)) ∧ 
      ∀a:ℕ,a<scratch.eval v → (a<target.eval v ∨ target.eval v+n ≤ a) → out a=m a:=by
  let T:=scratch.eval v
  let D:=target.eval v
  let P:=fun i=>(p i).at_ v
  let C:=store c n pick
  let middle:=rows 0 m (lower C P T).body
  have code:(update c n pick p scratch target).rows v=
      (lower C P T).body++NativeBinary.copyRows n (T+c.gates) D:=by
    rw [update,Family.rows,(exact_ C p scratch v).1,NativeBinary.copy_template]
    rfl
  rw [code,rows_append]
  have dis:D+n ≤ T+c.gates:=by change D+n ≤ T at room;omega
  constructor
  · intro j
    have cp:=NativeBinary.copy_value n (T+c.gates) D middle (Or.inr dis)
    rw [NativeBinary.view_ofFn middle] at cp
    exact (NativeBinary.view_field _ D n _ cp j).trans (stored_value c n pick P T fit m j)
  · intro a small miss
    exact (NativeBinary.copy_other n (T+c.gates) D a middle miss).trans
      (unchanged m T _ (correct C P T fit).above a small)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static.changed
