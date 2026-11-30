import Paper7.NormalBarrierSparseBudgetPlan
import Paper7.NativeDfsReplayFramedRequest

namespace Paper7.NormalBarrier.SparseBudget
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def decode (N:Term k):Plan k:=bindUnary N (.constant 0) (bindUnary N.up (succT index) (boundGate N.up.up index.up index))

theorem decoded (C:Circuit (Fin w)) (t:ℕ) (N:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (h:Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:N.eval v+1≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (decode N) v=LowWeight.Physical.Raw.bare C (SparsePhysical.radius w t):=by
  let B:=Code.width w C.gates;let e:=extend v w;let tail_:=boundGate N.up.up index.up index
  let rest:=bindUnary N.up (succT index) tail_
  have whole:=h.length_;have span:=h.size_;change (Code.write C).length=C.gates*(6+2*B)+4*B+1 at span
  have base:=room;rw [power_base] at base
  have fst_:=unary_bind N (.constant 0) rest v m cap U w h.wires (by omega) money (by change 0+N.eval v<cap;omega)
  have off:(succT (index:Term (k+1))).eval e=w+1:=congrArg (·+1) (index_value ..)
  have snd_:=unary_bind N.up (succT index) tail_ e m cap U B (by rw [off];exact h.width)
    (by rw [Term.lifted];omega) (by rw [Term.lifted];exact money) (by rw [off,Term.lifted];omega)
  have out:=gated C t N.up.up index.up index (extend e B) m cap U (by rw [Term.lifted,index_value]) (index_value ..)
    (by simpa only [e,Term.lifted] using h) (by simpa only [e,power_base,Term.lifted] using grid)
    (by simpa only [e,Term.lifted] using money) (by simpa only [e,power_base,Term.lifted] using room)
  exact fst_.trans (snd_.trans out)

theorem parser:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀{w} (C:Circuit (Fin w)) (t:ℕ),f (Fields.word (listed C t))=Fields.word (LowWeight.Physical.Raw.bare C (SparsePhysical.radius w t)):=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,o,f,A,e,phys,word_⟩:=plain_plan (family base n) (decode n) (succT n) cap
  refine ⟨D,o,f,A,e,phys,?_⟩;intro w C t
  let ys:=listed C t;let v:=fun _:Fin 1=>ys.length;let start:=memory ys;let mid:=rows 0 start ((family base n).rows v)
  obtain ⟨grid,keep⟩:=power_grid base n v start
  have data:=data_ C t mid (fun i hi=>keep i (by change i<ys.length at hi;change i<ys.length+ys.length+2;omega))
  have high:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  have res:=decoded C t n v mid (cap.eval v) ((succT n).eval v) data grid le_rfl high
  have actual:=word_ (Fields.word ys) (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at actual
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (actual.trans res))

end Paper7.NormalBarrier.SparseBudget
#print axioms Paper7.NormalBarrier.SparseBudget.parser

