import Paper7.NormalBarrierSparseBudgetSource
import Paper7.CircuitFeedbackRawParser
import Paper7.NormalBarrierSparseBallVerdict

namespace Paper7.NormalBarrier.SparseBudget
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def clip (W j:Term k):=W.minus (W.minus j)
theorem clip_value (W j:Term k) (v:Fin k→ℕ):(clip W j).eval v=min (W.eval v) (j.eval v):=by
  change W.eval v-(W.eval v-j.eval v)=_;omega
def level (N W B G:Term k):=
  let size_:=CircuitBlocks.Feedback.Search.Raw.size G B
  clip W ((N.minus ((succT W).plus size_)).minus (.constant 1))
def emit (N W B G:Term k):Plan k:=
  let size_:=CircuitBlocks.Feedback.Search.Raw.size G B
  .seq (interval (succT W) size_) (word (powerBase N) N B (level N W B G))

theorem emitted (C:Circuit (Fin w)) (t:ℕ) (N W B G:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (wi:W.eval v=w) (gd:G.eval v=C.gates) (width_:B.eval v=Code.width w C.gates)
    (h:Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:N.eval v+1≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (emit N W B G) v=LowWeight.Physical.Raw.bare C (SparsePhysical.radius w t):=by
  let L:=CircuitBlocks.Feedback.Search.Raw.size G B;let A:=succT W;let k:=SparsePhysical.radius w t
  have file:L.eval v=(Code.write C).length :=by change (CircuitBlocks.Feedback.Search.Raw.size G B).eval v=_;rw [CircuitBlocks.Feedback.Search.Raw.size_value,gd,width_,←h.size_]
  have at_:A.eval v=w+1:=congrArg (·+1) wi
  have len:=h.length_;have size_:=h.size_;have budget:=room;rw [power_base] at budget
  have fits:k≤w:=min_le_left .. 
  have rk:(level N W B G).eval v=k:=by
    rw [level,clip_value]
    change min (W.eval v) (N.eval v-(W.eval v+1+L.eval v)-1)=_
    rw [wi,file,len];change min w _=min w (Nat.log 2 t);congr 1;omega
  have copy:=interval_ A L U v m cap (by omega) (by omega)
  rw [at_,file,h.body] at copy
  have space:=Code.room w C.gates
  have field:=word_ (powerBase N) N B (level N W B G) U v m cap grid (by omega) (by omega) (by omega)
    (by rw [width_,rk];omega)
  rw [width_,rk] at field
  exact congrArg₂ List.append copy field

def boundGate (N W B:Term k):Plan k:=
  bindField (powerBase N) N (CircuitBlocks.Feedback.Search.Raw.gatesAt W B) B (emit N.up W.up B.up index)

theorem gated (C:Circuit (Fin w)) (t:ℕ) (N W B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (wi:W.eval v=w) (width_:B.eval v=Code.width w C.gates)
    (h:Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:N.eval v+1≤U) (room:(powerBase N).eval v≤cap):
    text_ U m cap (boundGate N W B) v=LowWeight.Physical.Raw.bare C (SparsePhysical.radius w t):=by
  let a:=CircuitBlocks.Feedback.Search.Raw.gatesAt W B;let bits:=Code.width w C.gates
  have where_:a.eval v=w+1+(bits+1)+bits:=by change W.eval v+1+(B.eval v+1)+B.eval v=_;rw [wi,width_]
  have len:=h.length_;have size_:=h.size_;have budget:=room;rw [power_base] at budget
  have g:C.gates≤C.gates*(6+2*bits):=Nat.le_mul_of_pos_right _ (by omega)
  change (Code.write C).length=C.gates*(6+2*bits)+4*bits+1 at size_
  have wdim:B.eval v=bits:=width_
  have small:w+1+(bits+1)+bits+bits≤cap:=by omega
  have valid:=Code.room w C.gates
  have one:=field_bind (powerBase N) N a B (emit N.up W.up B.up index) v m cap U C.gates grid
    (by omega) (by omega) money
    (by rw [where_,wdim];exact small)
    (by rw [width_];omega) (by rw [where_,width_];exact h.gates)
  have rest:=emitted C t N.up W.up B.up index (extend v C.gates) m cap U (by rwa [Term.lifted]) (index_value ..)
    (by rwa [Term.lifted]) (by simpa only [Term.lifted] using h) (by simpa only [power_base,Term.lifted] using grid)
    (by simpa only [Term.lifted] using money) (by simpa only [power_base,Term.lifted] using room)
  exact one.trans rest

end Paper7.NormalBarrier.SparseBudget
#print axioms Paper7.NormalBarrier.SparseBudget.emitted
#print axioms Paper7.NormalBarrier.SparseBudget.gated

