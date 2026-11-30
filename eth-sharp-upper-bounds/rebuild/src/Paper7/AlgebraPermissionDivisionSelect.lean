import Paper7.AlgebraPermissionDivisionBits
import Paper7.AlgebraPermissionDivisionArithmetic

/-! Compare the trial remainder with the divisor and form the actual
conditional subtrahend while retaining the exact quotient bit. -/
namespace Paper7.PermissionDivisionSelect
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionBits PermissionDivisionArithmetic
def mark (d:ℕ):=d+3
def dest (d:ℕ):=d+4
def rows_ (w a b d:ℕ):List Row:=
  lessRows w a b d++[gate d d (mark d) (fun t _=>!t)]++maskRows w b (mark d) (dest d)

def block (w a b d:Term k):Family k:=.seq (lessTemplate w a b d)
  (.seq (gateTemplate d d (d.plus (.constant 3)) (fun t _=>!t))
    (maskTemplate w b (d.plus (.constant 3)) (d.plus (.constant 4))))

theorem printed (w a b d:Term k) (v:Fin k→ℕ):
    (block w a b d).rows v=rows_ (w.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  simp [block,Family.rows,less_template,mask_template,gateTemplate,Term.plus,Term.eval,Bin.eval,
    rows_,mark,dest,gate,List.append_assoc]

theorem before (w a b d:ℕ) (m:ℤ→Bool) (ha:a+w≤d) (hb:b+w≤d) (j:ℕ) (hj:j<d):
    rows 0 m (rows_ w a b d) j=m j:=by
  rw [rows_,rows_append,rows_append,maskRows,map_old _ _ _ _ _ _ j (by unfold dest;omega)]
  simp (disch:=omega) [rows,gate_value,mark,if_neg,less_old w a b d m ha hb j hj]

theorem value (w a b d z y:ℕ) (m:ℤ→Bool) (ha:a+w≤d) (hb:b+w≤d) (hz:z<2^w) (hy:y<2^w)
    (av:view m a w=BitStream.low w z []) (bv:view m b w=BitStream.low w y []):
    let R:=rows 0 m (rows_ w a b d)
    R (mark d)=hit z y ∧ view R (dest d) w=BitStream.low w (if hit z y then y else 0) []:=by
  let t:=rows 0 m (lessRows w a b d)
  let s:=writeRow 0 t (gate d d (mark d) (fun v _=>!v))
  have flag:t d=decide (z<y):=less_value w a b d z y m ha hb hz hy av bv
  have bit:s (mark d)=hit z y:=by
    by_cases ok:z<y
    · simp [s,gate_value,flag,hit,ok,Nat.not_le.mpr ok]
    · simp [s,gate_value,flag,hit,ok,Nat.le_of_not_lt ok]
  have old (j:ℕ) (hj:j<d):s j=m j:=by
    simp (disch:=omega) [s,gate_value,mark,if_neg,t,less_old w a b d m ha hb j hj]
  have yv:view s b w=BitStream.low w y []:=(below_view m s d b w old hb).trans bv
  simp only [rows_,rows_append,rows]
  change rows 0 s (maskRows w b (mark d) (dest d)) (mark d)=_ ∧ _
  refine ⟨(map_old w _ _ (dest d) _ s (mark d) (by unfold mark dest;omega)).trans bit,?_⟩
  rw [mask_low w b (mark d) (dest d) y s (by unfold dest;omega) (by unfold mark dest;omega) yv,bit]

#print axioms before
#print axioms value
end Paper7.PermissionDivisionSelect
