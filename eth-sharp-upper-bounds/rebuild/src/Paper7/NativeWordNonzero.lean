import Paper7.NativeBinaryEqualityTemplate
import Paper7.NativeBinaryMapTemplate
import Paper7.NativeBinaryWords
import Paper7.NativeBinaryView

namespace Paper7.NativeWordNonzero
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def flag (w d:Term h):Term h:=d.plus w
def program (w a d:Term h):Family h:=
  .seq (zeroTemplate w d) (.seq (equalTemplate w a d (flag w d))
    (gateTemplate (flag w d) (flag w d) (flag w d) (fun bit _=>!bit)))

theorem low_eq_zero (w x:ℕ) (small:x<2^w):BitStream.low w x []=BitStream.low w 0 [] ↔ x=0:=by
  constructor
  · intro h
    rw [low_digits,low_digits,List.ofFn_inj] at h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i<w
    · exact congrFun h ⟨i,hi⟩
    · have bound:x<2^i:=small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt bound,Nat.zero_testBit]
      rfl
  · rintro rfl;rfl

theorem computed (w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:ℕ)
    (small:x<2^(w.eval v)) (fit:a.eval v+w.eval v≤d.eval v)
    (raw:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x []):
    let out:=rows 0 m ((program w a d).rows v)
    out ((flag w d).eval v)=decide (x≠0) ∧ ∀j:ℕ,j<d.eval v → out j=m j:=by
  let one:=rows 0 m (zeroRows (w.eval v) (d.eval v))
  let two:=rows 0 one (equalRows (w.eval v) (a.eval v) (d.eval v) (d.eval v+w.eval v))
  have old:∀j:ℕ,j<d.eval v → one j=m j:=fun j hj=>map_old _ _ _ _ _ _ j hj
  have xr:view one (a.eval v) (w.eval v)=BitStream.low (w.eval v) x []:=
    (below_view m one (d.eval v) _ _ old fit).trans raw
  have zero:view one (d.eval v) (w.eval v)=BitStream.low (w.eval v) 0 []:=zero_value _ _ m
  have eq_:two (d.eval v+w.eval v:ℕ)=decide (x=0):=by
    have h:=equal_value (w.eval v) (a.eval v) (d.eval v) (d.eval v+w.eval v) one (by omega) le_rfl
    simp only [xr,zero,low_eq_zero _ _ small] at h
    exact h
  have kept:∀j:ℕ,j<d.eval v → two j=m j:=by
    intro j hj
    exact (equal_old _ _ _ _ one (by omega) le_rfl j (by omega)).trans (old j hj)
  simp only [program,Family.rows,rows_append,zero_template,equal_printed,gateTemplate,rows,
    flag,Term.plus,Term.eval,Bin.eval]
  constructor
  · change writeRow 0 two (gate (d.eval v+w.eval v) (d.eval v+w.eval v) (d.eval v+w.eval v) (fun bit _=>!bit))
      (d.eval v+w.eval v:ℕ)=_
    rw [gate_value,if_pos rfl]
    rw [eq_,←decide_not]
  · intro j hj
    change writeRow 0 two (gate (d.eval v+w.eval v) (d.eval v+w.eval v) (d.eval v+w.eval v) (fun bit _=>!bit)) j=_
    rw [gate_value,if_neg (by omega)]
    exact kept j hj

end Paper7.NativeWordNonzero
#print axioms Paper7.NativeWordNonzero.computed
