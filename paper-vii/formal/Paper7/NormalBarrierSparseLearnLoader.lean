import Paper7.NormalBarrierSparseLearnInputSpan

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner.Loader
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit PermissionExposedPublicPowers
open QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeDfsNetwork.Directory.File.Named
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def boundGate (N W B:Term k):Plan k:=
  bindField (powerBase N) N (CircuitBlocks.Feedback.Search.Raw.gatesAt W B) B (finish N.up W.up B.up index)

theorem gated (C:Circuit (Fin w)) (t:ℕ) (N W B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (wi:W.eval v=w) (width_:B.eval v=Code.width w C.gates)
    (h:SparseBudget.Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (whole:view m 0 (SparseBudget.listed C t).length=SparseBudget.listed C t)
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:N.eval v+1≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (boundGate N W B) v=envelope C t:=by
  let a:=CircuitBlocks.Feedback.Search.Raw.gatesAt W B;let bits:=Code.width w C.gates
  have where_:a.eval v=w+1+(bits+1)+bits:=by change W.eval v+1+(B.eval v+1)+B.eval v=_;rw [wi,width_]
  have len:=h.length_;have size_:=h.size_;have budget:=room;rw [power_base] at budget
  have g:C.gates≤C.gates*(6+2*bits):=Nat.le_mul_of_pos_right _ (by omega)
  change (Code.write C).length=C.gates*(6+2*bits)+4*bits+1 at size_
  have wdim:B.eval v=bits:=width_
  have small:w+1+(bits+1)+bits+bits≤cap:=by omega
  have valid:=Code.room w C.gates
  have one:=field_bind (powerBase N) N a B (finish N.up W.up B.up index) v m cap U C.gates grid
    (by omega) (by omega) money
    (by rw [where_,wdim];exact small)
    (by rw [width_];omega) (by rw [where_,width_];exact h.gates)
  have rest:=emitted C t N.up W.up B.up index (extend v C.gates) m cap U (by rwa [Term.lifted]) (index_value ..)
    (by rwa [Term.lifted]) (by simpa only [Term.lifted] using h) whole
    (by simpa only [Term.lifted] using money) (by rw [Term.lifted];omega)
  exact one.trans rest

def decode (N:Term k):Plan k:=bindUnary N (.constant 0) (bindUnary N.up (succT index) (boundGate N.up.up index.up index))

theorem decoded (C:Circuit (Fin w)) (t:ℕ) (N:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (h:SparseBudget.Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (whole:view m 0 (SparseBudget.listed C t).length=SparseBudget.listed C t)
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:N.eval v+1≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (decode N) v=envelope C t:=by
  let B:=Code.width w C.gates;let e:=extend v w;let tail_:=boundGate N.up.up index.up index
  let rest:=bindUnary N.up (succT index) tail_
  have len:=h.length_;have span:=h.size_;change (Code.write C).length=C.gates*(6+2*B)+4*B+1 at span
  have base:=room;rw [power_base] at base
  have fst_:=unary_bind N (.constant 0) rest v m cap U w h.wires (by omega) money (by change 0+N.eval v<cap;omega)
  have off:(succT (index:Term (k+1))).eval e=w+1:=congrArg (·+1) (index_value ..)
  have snd_:=unary_bind N.up (succT index) tail_ e m cap U B (by rw [off];exact h.width)
    (by rw [Term.lifted];omega) (by rw [Term.lifted];exact money) (by rw [off,Term.lifted];omega)
  have out:=gated C t N.up.up index.up index (extend e B) m cap U (by rw [Term.lifted,index_value]) (index_value ..)
    (by simpa only [e,Term.lifted] using h) whole (by simpa only [e,power_base,Term.lifted] using grid)
    (by simpa only [e,Term.lifted] using money) (by simpa only [e,power_base,Term.lifted] using room)
  exact fst_.trans (snd_.trans out)

theorem parser:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀{w} (C:Circuit (Fin w)) (t:ℕ),f (Fields.word (SparseBudget.listed C t))=Fields.word (envelope C t):=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,o,f,A,e,phys,word_⟩:=plain_plan (family base n) (decode n) (succT n) cap
  refine ⟨D,o,f,A,e,phys,?_⟩;intro w C t
  let ys:=SparseBudget.listed C t;let v:=fun _:Fin 1=>ys.length;let start:=memory ys;let mid:=rows 0 start ((family base n).rows v)
  obtain ⟨grid,keep⟩:=power_grid base n v start
  have held:agree ys.length mid start:=fun i hi=>keep i (by change i<ys.length+ys.length+2;omega)
  have data:=SparseBudget.data_ C t mid held
  have whole:view mid 0 ys.length=ys:=(view_stable 0 ys.length ys.length _ mid held (by omega)).trans (memory_view _)
  have high:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  have res:=decoded C t n v mid (cap.eval v) ((succT n).eval v) data whole grid le_rfl high
  have actual:=word_ (Fields.word ys) (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at actual
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (actual.trans res))

end Paper7.NormalBarrier.SparseLearner.Loader
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.parser

