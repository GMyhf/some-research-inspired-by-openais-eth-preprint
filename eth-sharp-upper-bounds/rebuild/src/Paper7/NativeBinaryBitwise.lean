import Paper7.NativeBinaryWords

/-! Bitwise word joins and word masks retain all underlying physical
cells. These are used only by the ordinary interpreter, not by the
restricted private arithmetic syntax. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision

theorem word_at (m : ℤ→Bool) (a w : ℕ) (x : Word w) :
    view m a w=encode w x ↔ ∀i : Fin w,m (a+i:ℕ)=x.val.testBit i := by
  rw [view_ofFn,encode,low_digits,List.ofFn_inj]
  exact funext_iff

theorem low_at (m : ℤ→Bool) (a w x : ℕ) :
    view m a w=BitStream.low w x [] ↔ ∀i : Fin w,m (a+i:ℕ)=x.testBit i := by
  rw [view_ofFn,low_digits,List.ofFn_inj]
  exact funext_iff

def joinRows (w a b d : ℕ) := mapRows w (fun i=>a+i) (fun i=>b+i) d (· || ·)

theorem join_value (w a b d x y : ℕ) (m : ℤ→Bool) (ha : a+w≤d) (hb : b+w≤d)
    (ax : view m a w=BitStream.low w x []) (by_ : view m b w=BitStream.low w y []) :
    view (rows 0 m (joinRows w a b d)) d w=BitStream.low w (x ||| y) [] := by
  rw [joinRows,map_value w _ _ d _ m (by intro i hi;omega) (by intro i hi;omega),low_digits]
  apply congrArg List.ofFn
  funext i
  rw [(low_at ..).mp ax i,(low_at ..).mp by_ i,Nat.testBit_or]

theorem mask_zero (w a b d : ℕ) (m : ℤ→Bool) (ha : a+w≤d) (hb : b<d) (bit : m b=false) :
    view (rows 0 m (maskRows w a b d)) d w=BitStream.low w 0 [] := by
  rw [mask_value w a b d m ha hb,bit]
  simp only [Bool.and_false]
  change List.map (Function.const Bool false) (view m a w)=_
  rw [List.map_const,view_ofFn,List.length_ofFn,low_zero]

theorem mask_copy (w a b d : ℕ) (m : ℤ→Bool) (ha : a+w≤d) (hb : b<d) (bit : m b=true) :
    view (rows 0 m (maskRows w a b d)) d w=view m a w := by
  rw [mask_value w a b d m ha hb,bit]
  simp

theorem zero_word (w d : ℕ) (m : ℤ→Bool) :
    view (rows 0 m (zeroRows w d)) d w=encode w 0 := by
  rw [zero_value,show (0:Word w)=(0:ℕ) by simp,encode_cast]

#print axioms join_value
end Paper7.NativeBinary
