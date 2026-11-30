import Paper7.CircuitFeedbackRawFrame
import Paper7.CircuitBlocksBoundaryPlainPlan

namespace Paper7.CircuitBlocks.Feedback.Search.Raw
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.Emit NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def gatesAt (W B:Term k):=((succT W).plus (succT B)).plus B
def measure (N W B:Term k):Plan k:=
  bindField (powerBase N) N (gatesAt W B) B (finish N.up W.up index B.up)

theorem measured_ (N W T:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap U w g B k h:ℕ) (xs:List Bool)
    (r:Ready N v m cap U w g B k h xs) (wi:W.eval v=w) (bytes:T.eval v=B):
    text_ U m cap (measure N W T) v=Fields.bits (RawFamily.binarySource (by decide:6≤252) (values xs.length w g B k h) xs):=by
  have pos:(gatesAt W T).eval v=w+1+(B+1)+B:=by change W.eval v+1+(T.eval v+1)+T.eval v=_;rw [wi,bytes]
  have full:=r.header.length_;have sr:=r.header.size_;have enough:=r.space;rw [power_base] at enough
  have names:=r.header.names;have pw:=r.bits
  let todo:=finish N.up W.up index T.up
  have step:=field_bind (powerBase N) N (gatesAt W T) T todo v m cap U g r.grid (by rw [bytes];omega) (by omega) r.plenty
    (by rw [pos,bytes];omega) (by rw [bytes];omega) (by rw [pos,bytes];exact r.header.gate)
  exact step.trans (finished N.up W.up index T.up (extend v g) m cap U w g B k h xs (r.lift g)
    ((Term.lifted ..).trans wi) (index_value ..) ((Term.lifted ..).trans bytes))

def decode (N:Term d):Plan d:=
  bindUnary N (.constant 0) (bindUnary N.up (succT index) (measure N.up.up index.up index))

theorem decoded (N:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap U w g B k h:ℕ) (xs:List Bool)
    (r:Ready N v m cap U w g B k h xs):
    text_ U m cap (decode N) v=Fields.bits (RawFamily.binarySource (by decide:6≤252) (values xs.length w g B k h) xs):=by
  let e:=extend v w;let last_:=measure N.up.up index.up index;let second:=bindUnary N.up (succT index) last_
  have whole:=r.header.length_;have cen:=r.space;rw [power_base] at cen
  have first_:=unary_bind N (.constant 0) second v m cap U w r.header.width (by omega) r.plenty (by change 0+N.eval v<cap;omega)
  have off:(succT index).eval e=w+1:=congrArg (·+1) (index_value ..)
  have tail_:=unary_bind N.up (succT index) last_ e m cap U B (by rw [off];exact r.header.bits)
    (by rw [Term.lifted];omega) (by rw [Term.lifted];exact r.plenty) (by rw [off,Term.lifted];omega)
  exact first_.trans (tail_.trans (measured_ N.up.up index.up index (extend e B) m cap U w g B k h xs ((r.lift w).lift B)
    (by rw [Term.lifted,index_value]) (index_value ..)))

theorem parser:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D a f (fun n=>C*(n+1)^e) ∧
    ∀{w g:ℕ} (p:Graph w g) (o:Fin g) (k h:ℕ),k≤w+g → h≤w →
    f (Fields.word (listed p o k h))=payload p o k h:=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,a,f,C,e,steps,word_⟩:=plain_plan (family base n) (decode n) (succT n) cap
  refine ⟨D,a,f,C,e,steps,?_⟩;intro w g p o k h kb hb
  let ys:=listed p o k h;let v:=fun _:Fin 1=>ys.length;let start:=memory ys;let mid:=rows 0 start ((family base n).rows v)
  have N:n.eval v=ys.length:=rfl
  obtain ⟨grid,keep⟩:=power_grid base n v start
  have head_:=read_header p o k h mid (fun i hi=>keep i (by change i<ys.length at hi;rw [show base=powerBase n from rfl,power_base,N];omega))
  have high:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  let B:=CircuitEncoding.Code.width w g
  have ready:Ready n v mid (cap.eval v) ((succT n).eval v) w g B k h (source p o):=
    ⟨head_,grid,le_rfl,high,kb,hb,CircuitEncoding.Code.room w g⟩
  have given:=decoded n v mid (cap.eval v) ((succT n).eval v) w g B k h (source p o) ready
  have actual:=word_ (Fields.word ys) (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at actual
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (actual.trans given)).trans (Fields.word_bits _))

end Paper7.CircuitBlocks.Feedback.Search.Raw
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.parser

