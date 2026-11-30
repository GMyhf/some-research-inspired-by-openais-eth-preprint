import Paper7.AlgebraPermissionUniversalPascalPhysical
import Paper7.NativeBinaryMapDisjoint

/-! Every original query bit placed above the public Pascal array
survives the actual computation of the modulus, including its final
carry scratch. This permits one physical end-to-end evaluator. -/
namespace Paper7.PermissionUniversalPascal
open NativeBinary WordSimulation.MultiTape Interpreter Flat

theorem column_high (a b d s j:ℕ) (m:ℤ→Bool) (lo:d<j) (hi:s+4≤j):rows 0 m (columnRows a b d s) j=m j:=by
  simp only [columnRows,rows,gate_value]
  repeat' rw [if_neg (by omega)]

theorem ripple_high (w a b d s j:ℕ) (m:ℤ→Bool) (lo:d+w≤j) (hi:s+4≤j):rows 0 m (rippleRows w a b d s) j=m j:=by
  induction w generalizing a b d m with
  | zero=>rfl
  | succ w ih=>rw [rippleRows,rows_append,ih _ _ _ _ (by omega),column_high _ _ _ _ _ _ (by omega) hi]

theorem add_high (w a b d s j:ℕ) (m:ℤ→Bool) (c:Bool) (lo:d+w≤j) (hi:s+4≤j):rows 0 m (addRows w a b d s c) j=m j:=by
  rw [addRows,rows,ripple_high _ _ _ _ _ _ _ lo hi,setCarry,gate_value,if_neg (by omega)]

theorem one_high (w d j:ℕ) (m:ℤ→Bool) (h:d+(w+1)≤j):rows 0 m (one w d) j=m j:=by
  rw [one,rows,zeroRows,map_outside _ _ _ _ _ _ _ (Or.inr (by omega)),setCarry,gate_value,if_neg (by omega)]

theorem in_array (w C S i j:ℕ) (h:i≤S) (q:j≤C):addr w C i j+(w+1)≤scratch w C S:=
  (before w C i j q).trans (row w C _ _ (by omega))

theorem line_high (w C S i n j:ℕ) (m:ℤ→Bool) (low:i<S) (cols:n≤C) (hi:scratch w C S+4≤j):
    rows 0 m (line w C i S n) j=m j:=by
  induction n with
  | zero=>exact one_high _ _ _ _ ((in_array w C S (i+1) 0 (by omega) (by omega)).trans (by omega))
  | succ n ih=>
    rw [line,rows_append,step,add_high _ _ _ _ _ _ _ _ ((in_array w C S (i+1) (n+1) (by omega) cols).trans (by omega)) hi,ih (by omega)]

theorem start_high (w C S n j:ℕ) (m:ℤ→Bool) (cols:n≤C) (hi:scratch w C S+4≤j):
    rows 0 m (start w C n) j=m j:=by
  induction n with
  | zero=>exact one_high _ _ _ _ ((in_array w C S 0 0 (by omega) (by omega)).trans (by omega))
  | succ n ih=>rw [start,rows_append,one_high _ _ _ _ ((in_array w C S 0 (n+1) (by omega) cols).trans (by omega)),ih (by omega)]

theorem grid_high (w C S i j:ℕ) (m:ℤ→Bool) (depth:i≤S) (hi:scratch w C S+4≤j):
    rows 0 m (grid w C S i) j=m j:=by
  induction i with
  | zero=>exact start_high w C S C j m le_rfl hi
  | succ i ih=>rw [grid,rows_append,line_high _ _ _ _ _ _ _ (by omega) le_rfl hi,ih (by omega)]

def rawAt (w C S:ℕ):ℕ:=scratch w C S+3*(w+1)+4

theorem raw_survives (w C S j:ℕ) (m:ℤ→Bool) (hi:rawAt w C S≤j):
    rows 0 m (grid w C S S++finish w C S) j=m j:=by
  unfold rawAt at hi
  rw [finish,rows_append,rows_append,add_high _ _ _ _ _ _ _ _ (by omega) (by omega),one_high _ _ _ _ (by omega),
    grid_high _ _ _ _ _ _ le_rfl (by omega)]

#print axioms raw_survives
end Paper7.PermissionUniversalPascal
