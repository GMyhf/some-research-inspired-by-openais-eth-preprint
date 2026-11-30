import Paper7.NativeBinaryMap

/-! Zero, complement and a multiplier-bit mask are actual row programs. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

theorem view_ofFn (m : ℤ→Bool) (a w : ℕ) :
    view m a w=List.ofFn (fun i : Fin w=>m (a+i:ℕ)) := by
  induction w generalizing a with
  | zero=>simp [view]
  | succ w ih=>
    rw [view,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    omega

theorem low_zero (w : ℕ) : BitStream.low w 0 []=List.replicate w false := by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [BitStream.low,ih,List.replicate_succ]

def zeroRows (w d : ℕ) := mapRows w (fun _=>0) (fun _=>0) d (fun _ _=>false)

theorem zero_value (w d : ℕ) (m : ℤ→Bool) :
    view (rows 0 m (zeroRows w d)) d w=BitStream.low w 0 [] := by
  induction w generalizing d m with
  | zero=>rfl
  | succ w ih=>
    change view (rows 0 (writeRow 0 m (gate 0 0 d (fun _ _=>false))) (zeroRows w (d+1))) d (w+1)=_
    rw [view,BitStream.low]
    congr 1
    · rw [zeroRows,map_old w _ _ (d+1) _ _ d (by omega)]
      simp [gate_value]
    · exact ih (d+1) _

def maskRows (w a b d : ℕ) := mapRows w (fun i=>a+i) (fun _=>b) d (· && ·)

theorem mask_value (w a b d : ℕ) (m : ℤ→Bool) (ha : a+w≤d) (hb : b<d) :
    view (rows 0 m (maskRows w a b d)) d w=(view m a w).map (fun x=>x && m b) := by
  rw [maskRows,map_value w _ _ d _ m (by intro i hi;omega) (by intro i hi;exact hb),view_ofFn,List.map_ofFn]
  rfl

theorem mask_low (w a b d x : ℕ) (m : ℤ→Bool) (ha : a+w≤d) (hb : b<d)
    (ax : view m a w=BitStream.low w x []) :
    view (rows 0 m (maskRows w a b d)) d w=BitStream.low w (if m b then x else 0) [] := by
  rw [mask_value w a b d m ha hb,ax]
  cases h : m b
  · simp only [Bool.and_false,Bool.false_eq_true,if_false]
    change List.map (Function.const Bool false) (BitStream.low w x [])=_
    rw [List.map_const,BitStream.low_length,List.length_nil,Nat.add_zero,low_zero]
  · simp

def complementRows (w a d : ℕ) := mapRows w (fun i=>a+i) (fun i=>a+i) d (fun x _=>!x)

theorem complement_value (w a d : ℕ) (m : ℤ→Bool) (ha : a+w≤d) :
    view (rows 0 m (complementRows w a d)) d w=(view m a w).map (!·) := by
  rw [complementRows,map_value w _ _ d _ m (by intro i hi;omega) (by intro i hi;omega),view_ofFn,List.map_ofFn]
  rfl

theorem low_complement (w x : ℕ) (hx : x<2^w) :
    (BitStream.low w x []).map (!·)=BitStream.low w (2^w-1-x) [] := by
  induction w generalizing x with
  | zero=>rfl
  | succ w ih=>
    have half : x/2<2^w:=by rw [pow_succ] at hx;omega
    have powpos : 0<2^w:=by positivity
    have last : (2^(w+1)-1-x)/2=2^w-1-x/2:=by rw [pow_succ];omega
    have bit : (!decide (x%2=1))=decide ((2^(w+1)-1-x)%2=1):=by
      rw [pow_succ] at hx ⊢
      by_cases h : x%2=1 <;> simp [h] <;> omega
    rw [BitStream.low,List.map_cons,BitStream.low,bit,last,ih _ half]

#print axioms mask_low
#print axioms low_complement
end Paper7.NativeBinary
