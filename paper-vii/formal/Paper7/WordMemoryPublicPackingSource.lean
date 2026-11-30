import Paper7.WordMemoryPublicPackingRow
import Paper7.WordMemoryPublicEventGeometry
import Paper7.WordMemoryPublicProcessorExecution

/-! Traverse the padded bank by a bounded public counter loop. Live
rows use their original posted-field addresses. Padded rows use a real
cleared row in the same bank. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public Bitonic
open Bitonic.PublicAIG.Render (offset)
open ProcessorTrace (pinWidth requestAt)

def selectLE (a b : Term p) (left_ right_ : Source p):Source p where
  printer:=ifLE a b left_.printer right_.printer
  chunks:=fun v=>if a.eval v ≤ b.eval v then left_.chunks v else right_.chunks v
  exact_:=by intro v;rw [le_test];split <;>apply Source.exact_
def widthTerm (b B : ℕ) (t : Term p):Term p:=offset ((.constant (B+1):Term p).plus t) (b+1)
theorem width_value (b B : ℕ) (t : Term p) (v : Fin p → ℕ):
    (widthTerm b B t).eval v=PackedLog.width b B (t.eval v):=rfl

def body (c : Processor s b B) (n S k base dummy j : Term p):Source p:=
  let D:=Events.slotTerm base (widthTerm b B k) j
  let real:=offset (ProcessorTrace.startTerm c j) (ProcessorTrace.postedOffset c)
  selectLE (offset j 1) n (rowPlan b B S k j real D) (rowPlan b B S k j dummy D)
def portNo (c : Processor s b B) (n dummy j : ℕ):=
  if j<n then ProcessorTrace.start c j+ProcessorTrace.postedOffset c else dummy
def packLoop (c : Processor s b B) (n S k base dummy : Term p):Source p:=
  loop S (body c n.up S.up k.up base.up dummy.up index)

theorem body_value (c : Processor s b B) (n S k base dummy j : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (dy:S.eval v=slots (k.eval v))
    (space:portNo c (n.eval v) (dummy.eval v) (j.eval v)+pinWidth b B ≤ base.eval v):
    let W:=PackedLog.width b B (k.eval v)
    let D:=slot (base.eval v) W (j.eval v)
    let q:=portNo c (n.eval v) (dummy.eval v) (j.eval v)
    let out:=result ((body c n S k base dummy j).chunks v) m
    out.2=[] ∧ (∀i:Fin W,out.1 (D+i.val:ℕ)=lane (k.eval v) (j.eval v) (requestAt (b:=b) (B:=B) m q) i.val) ∧
      ∀a:ℕ,(a<D ∨ D+W ≤ a) → out.1 a=m a:=by
  let W:=PackedLog.width b B (k.eval v)
  let D:=Events.slotTerm base (widthTerm b B k) j
  let real:=offset (ProcessorTrace.startTerm c j) (ProcessorTrace.postedOffset c)
  have rd:D.eval v=slot (base.eval v) W (j.eval v):=Events.slot_value ..
  have ge:base.eval v ≤ D.eval v:=by rw [rd];exact Nat.le_add_right .. 
  have public_:real.eval v=ProcessorTrace.start c (j.eval v)+ProcessorTrace.postedOffset c:=by
    change (ProcessorTrace.startTerm c j).eval v+ProcessorTrace.postedOffset c=_;rw [ProcessorTrace.starts]
  by_cases present:j.eval v<n.eval v
  · have yes:(offset j 1).eval v ≤ n.eval v:=present
    have selected_:(body c n S k base dummy j).chunks v=(rowPlan b B S k j real D).chunks v:=if_pos yes
    rw [selected_]
    simp only [portNo,if_pos present] at space ⊢
    have one:=one_row b B S k j real D v m dy (by rw [public_];exact space.trans ge)
    rw [rd,public_] at one
    exact one
  · have no:¬(offset j 1).eval v ≤ n.eval v:=by change ¬j.eval v+1 ≤ _;omega
    have selected_:(body c n S k base dummy j).chunks v=(rowPlan b B S k j dummy D).chunks v:=if_neg no
    rw [selected_]
    simp only [portNo,if_neg present] at space ⊢
    have one:=one_row b B S k j dummy D v m dy (space.trans ge)
    rw [rd] at one;exact one

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.body_value
