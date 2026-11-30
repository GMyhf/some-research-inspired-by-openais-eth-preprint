import Paper7.NativeBinaryAddTemplate
import Paper7.NativeBinaryMultiply

/-! Unsigned comparison reads the actual binary word cells. Four fixed
Boolean rows update one comparison bit at each low-to-high column. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def compareBit (a b c : Bool) : Bool:=(!a && b)||((a==b)&&c)

def compareColumn (a b s : ℕ) : List Row:=
  [gate a b (s+1) (fun x y=>!x && y),
   gate a b (s+2) (· == ·),
   gate (s+2) s (s+2) (· && ·),
   gate (s+1) (s+2) s (· || ·)]

theorem compare_column (a b s : ℕ) (m : ℤ→Bool) (ha : a<s) (hb : b<s) :
    rows 0 m (compareColumn a b s) s=compareBit (m a) (m b) (m s) ∧
    ∀j : ℕ,j<s → rows 0 m (compareColumn a b s) j=m j := by
  constructor
  · simp (disch := omega) [compareColumn,rows,gate_value,compareBit,if_neg]
  · intro j hj
    simp (disch := omega) [compareColumn,rows,gate_value,if_neg]

def compareRows : ℕ→ℕ→ℕ→ℕ→List Row
  | 0,_,_,_=>[]
  | w+1,a,b,s=>compareColumn a b s++compareRows w (a+1) (b+1) s

theorem compare_old (w a b s : ℕ) (m : ℤ→Bool) (ha : a+w≤s) (hb : b+w≤s)
    (j : ℕ) (hj : j<s) : rows 0 m (compareRows w a b s) j=m j := by
  induction w generalizing a b m with
  | zero=>rfl
  | succ w ih=>
    rw [compareRows,rows_append,ih (a+1) (b+1) _ (by omega) (by omega)]
    exact (compare_column a b s m (by omega) (by omega)).2 j hj

theorem compare_shift (x y : ℕ) (c : Bool) :
    (decide (x/2<y/2)|| (decide (x/2=y/2)&&compareBit (decide (x%2=1)) (decide (y%2=1)) c))=
      (decide (x<y)||(decide (x=y)&&c)) := by
  apply Bool.eq_iff_iff.mpr
  by_cases xa : x%2=1 <;> by_cases ya : y%2=1 <;> cases c <;>
    simp [compareBit,xa,ya] <;> omega

theorem compare_value (w a b s x y : ℕ) (m : ℤ→Bool)
    (ha : a+w≤s) (hb : b+w≤s) (hx : x<2^w) (hy : y<2^w)
    (ax : view m a w=BitStream.low w x []) (by_ : view m b w=BitStream.low w y []) :
    rows 0 m (compareRows w a b s) s=(decide (x<y)||(decide (x=y)&&m s)) := by
  induction w generalizing a b x y m with
  | zero=>
    have xz : x=0:=by simp only [pow_zero] at hx;omega
    have yz : y=0:=by simp only [pow_zero] at hy;omega
    simp only [xz,yz,compareRows,rows,lt_self_iff_false,decide_false,decide_true,Bool.true_and,Bool.false_or]
  | succ w ih=>
    let v:=rows 0 m (compareColumn a b s)
    obtain ⟨carry,old⟩:=compare_column a b s m (by omega) (by omega)
    have left:=List.cons.inj ax
    have right:=List.cons.inj by_
    have av : view v (a+1) w=BitStream.low w (x/2) []:=
      (below_view m v s (a+1) w old (by omega)).trans left.2
    have bv : view v (b+1) w=BitStream.low w (y/2) []:=
      (below_view m v s (b+1) w old (by omega)).trans right.2
    rw [compareRows,rows_append,ih (a+1) (b+1) (x/2) (y/2) v (by omega) (by omega)
      (by rw [pow_succ] at hx;omega) (by rw [pow_succ] at hy;omega) av bv]
    change v s=compareBit (m a) (m b) (m s) at carry
    rw [carry,left.1,right.1,compare_shift]

def lessRows (w a b s : ℕ):=setCarry s false::compareRows w a b s

theorem less_value (w a b s x y : ℕ) (m : ℤ→Bool)
    (ha : a+w≤s) (hb : b+w≤s) (hx : x<2^w) (hy : y<2^w)
    (ax : view m a w=BitStream.low w x []) (by_ : view m b w=BitStream.low w y []) :
    rows 0 m (lessRows w a b s) s=decide (x<y) := by
  let v:=writeRow 0 m (setCarry s false)
  have old (j : ℕ) (hj : j<s) : v j=m j:=by
    simp only [v,setCarry,gate_value,if_neg (by omega : (j:ℤ)≠s)]
  have left:=(below_view m v s a w old ha).trans ax
  have right:=(below_view m v s b w old hb).trans by_
  have value:=compare_value w a b s x y v ha hb hx hy left right
  have reset : v s=false:=by simp [v,setCarry,gate_value]
  simpa only [lessRows,rows,reset,Bool.and_false,Bool.or_false] using value

#print axioms less_value
end Paper7.NativeBinary
