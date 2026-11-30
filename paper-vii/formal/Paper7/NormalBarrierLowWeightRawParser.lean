import Paper7.NormalBarrierLowWeightRawFrame
import Paper7.CircuitBlocksBoundaryRawMachine
import Paper7.NativeDfsReplayFramedRequest

noncomputable section
namespace Paper7.NormalBarrier.LowWeight.Physical.Raw
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def decode (N:Term k):Plan k:=bindUnary N (.constant 0) (bindUnary N.up (succT index) (bindDegree N.up.up index.up index))

theorem decoded (C:Circuit (Fin w)) (d:ℕ) (N:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (small:d≤w)
    (data_:Raw.Header m (N.eval v) w (Code.width w C.gates) d (ExplicitFile.word C))
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:2*N.eval v+2≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (decode N) v=Fields.bits (midInput C d):=by
  let B:=Code.width w C.gates;let e:=extend v w;let last_:=bindDegree N.up.up index.up index
  let next_:=bindUnary N.up (succT index) last_
  have sz:=data_.size_;have lim:=data_.bound
  have base_:=room;rw [power_base] at base_
  have front:=unary_bind N (.constant 0) next_ v m cap U w data_.wires (by omega) (by omega) (by change 0+N.eval v<cap;omega)
  have a:(succT (index:Term (k+1))).eval e=w+1:=congrArg (·+1) (index_value ..)
  have next:=unary_bind N.up (succT index) last_ e m cap U B (by rw [a];exact data_.width)
    (by rw [Term.lifted];change Code.width w C.gates≤N.eval v;omega) (by rw [Term.lifted];omega)
    (by rw [a,Term.lifted];omega)
  have result:=degree_read C d N.up.up index.up index (extend e B) m cap U (by rw [Term.lifted,index_value])
    (index_value ..) small (by simpa only [e,power_base,Term.lifted] using grid)
    (by simpa only [e,Term.lifted] using money) (by simpa only [e,power_base,Term.lifted] using room)
    (by simpa only [e,Term.lifted] using data_)
  exact front.trans (next.trans result)

theorem parsed:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀{w:ℕ} (C:Circuit (Fin w)) (d:ℕ),d≤w→f (Fields.word (named C d))=midInput C d:=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,o,f,A,e,phys,word_⟩:=plain_plan (family base n) (decode n) base cap
  refine ⟨D,o,f,A,e,phys,?_⟩;intro w C d small
  let ys:=named C d;let v:=fun _:Fin 1=>ys.length;let m:=memory ys;let mid:=rows 0 m ((family base n).rows v)
  have N:n.eval v=ys.length:=rfl
  obtain ⟨grid,keep⟩:=power_grid base n v m
  have header:=measured C d mid (fun i hi=>keep i (by change i<ys.length at hi;change i<n.eval v+n.eval v+2;omega))
  have room:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  have clock:2*n.eval v+2≤base.eval v:=by change 2*n.eval v+2≤n.eval v+n.eval v+2;omega
  have result:=decoded C d n v mid (cap.eval v) (base.eval v) small header grid clock room
  have real:=word_ (Fields.word ys) (show 0<n.eval v+n.eval v+2 by omega)
  rw [Fields.bits_word] at real
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (real.trans result)).trans (Fields.word_bits _))

end Paper7.NormalBarrier.LowWeight.Physical.Raw
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.parsed

