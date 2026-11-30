import Paper7.NativeRadixEvaluate
import Paper7.NativeWordNaturalPower

namespace Paper7.NativeRootMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def bitAt (w c:Term h):Term h:=c.plus w
def candidateAt (w c:Term h):Term h:=(bitAt w c).plus w
def carryAt (w c:Term h):Term h:=(candidateAt w c).plus w
def candidate (w j c:Term h):Family h:=
  .seq (NativeRadixEvaluate.powerWord j w (bitAt w c))
    (addTemplate w c (bitAt w c) (candidateAt w c) (carryAt w c) false)

theorem candidate_written (w j c:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:ℕ)
    (raw:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) x []):
    let out:=rows 0 m ((candidate w j c).rows v)
    (∀i:ℕ,i<c.eval v+w.eval v → out i=m i) ∧
      view out ((candidateAt w c).eval v) (w.eval v)=BitStream.low (w.eval v) (x+2^j.eval v) []:=by
  have bv:(bitAt w c).eval v=c.eval v+w.eval v:=rfl
  have cv:(candidateAt w c).eval v=(bitAt w c).eval v+w.eval v:=rfl
  have sv:(carryAt w c).eval v=(candidateAt w c).eval v+w.eval v:=rfl
  let mid:=rows 0 m ((NativeRadixEvaluate.powerWord j w (bitAt w c)).rows v)
  have bit:=NativeRadixEvaluate.power_written j w (bitAt w c) v m
  have rawNow:view mid (c.eval v) (w.eval v)=BitStream.low (w.eval v) x []:=
    (below_view m mid ((bitAt w c).eval v) _ _ bit.2 (by rw [bv])).trans raw
  have value:=add_value (w.eval v) (c.eval v) ((bitAt w c).eval v) ((candidateAt w c).eval v)
    ((carryAt w c).eval v) x (2^j.eval v) mid false (by omega) (by rw [cv]) (by rw [sv]) rawNow bit.1
  simp only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] at value
  simp only [candidate,Family.rows,rows_append,add_template]
  exact ⟨fun i hi=>(add_old _ _ _ _ _ mid false (by omega) (by rw [cv]) (by rw [sv]) i (by omega)).trans
    (bit.2 i (by omega)),value⟩

end Paper7.NativeRootMachine
#print axioms Paper7.NativeRootMachine.candidate_written
