import Paper7.NativeBinaryRipple

/-! Reset the carry by an actual row, then execute the ripple. Source
blocks and earlier results are retained, including in the zero-width case. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def setCarry (s : ℕ) (c : Bool) : Row:=gate 0 0 s (fun _ _=>c)
def addRows (w a b d s : ℕ) (c : Bool) : List Row:=setCarry s c::rippleRows w a b d s

theorem carry_view (m : ℤ→Bool) (a w s : ℕ) (c : Bool) (low : a+w≤s) :
    view (writeRow 0 m (setCarry s c)) a w=view m a w := by
  apply view_congr
  intro i hi
  simp only [setCarry,gate_value]
  rw [if_neg (by omega)]

theorem add_old (w a b d s : ℕ) (m : ℤ→Bool) (c : Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s) (j : ℕ) (hj : j<d) :
    rows 0 m (addRows w a b d s c) j=m j := by
  change rows 0 (writeRow 0 m (setCarry s c)) (rippleRows w a b d s) j=_
  rw [ripple_old w a b d s _ ha hb hd j hj]
  simp only [setCarry,gate_value]
  rw [if_neg (by omega)]

theorem add_value (w a b d s x y : ℕ) (m : ℤ→Bool) (c : Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s)
    (ax : view m a w=BitStream.low w x [])
    (by_ : view m b w=BitStream.low w y []) :
    view (rows 0 m (addRows w a b d s c)) d w=BitStream.low w (x+y+BitStream.digit c) [] := by
  change view (rows 0 (writeRow 0 m (setCarry s c)) (rippleRows w a b d s)) d w=_
  apply ripple_low w a b d s x y _ c ha hb hd
  · exact (carry_view m a w s c (by omega)).trans ax
  · exact (carry_view m b w s c (by omega)).trans by_
  · simp [setCarry,gate_value]

theorem add_length (w a b d s : ℕ) (c : Bool) : (addRows w a b d s c).length=1+5*w := by
  simp only [addRows,List.length_cons,ripple_length];omega

theorem add_inside (w a b d s : ℕ) (c : Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s) : Inside (s+4) (addRows w a b d s c) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|later
  · dsimp [setCarry,gate];omega
  · exact ripple_inside w a b d s ha hb hd r later

#print axioms add_value
end Paper7.NativeBinary
