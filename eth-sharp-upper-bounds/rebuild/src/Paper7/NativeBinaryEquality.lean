import Paper7.NativeBinaryColumn
import Paper7.NativeBinaryView

/-! A real equality flag for two actual bit fields. The comparison
visits every input bit, initializes its accumulator and preserves both
input fields and the whole lower prefix. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def equalColumn (a b s:ℕ):List Row:=
  [gate a b (s+1) (· == ·),gate s (s+1) s (· && ·)]

theorem equal_column (a b s:ℕ) (m:ℤ→Bool):
    rows 0 m (equalColumn a b s) s=(m s && (m a == m b)) ∧
    ∀j:ℕ,j<s → rows 0 m (equalColumn a b s) j=m j:=by
  constructor
  · simp [equalColumn,rows,gate_value]
  · intro j hj
    simp (disch:=omega) [equalColumn,rows,gate_value,if_neg]

def equalLoop:ℕ→ℕ→ℕ→ℕ→List Row
  | 0,_,_,_=>[]
  | w+1,a,b,s=>equalColumn a b s++equalLoop w (a+1) (b+1) s

theorem equal_loop_old (w a b s:ℕ) (m:ℤ→Bool) (ha:a+w≤s) (hb:b+w≤s)
    (j:ℕ) (hj:j<s):rows 0 m (equalLoop w a b s) j=m j:=by
  induction w generalizing a b m with
  | zero=>rfl
  | succ w ih=>
    rw [equalLoop,rows_append,ih (a+1) (b+1) _ (by omega) (by omega)]
    exact (equal_column a b s m).2 j hj

theorem equal_loop_value (w a b s:ℕ) (m:ℤ→Bool) (ha:a+w≤s) (hb:b+w≤s):
    rows 0 m (equalLoop w a b s) s=(m s && decide (view m a w=view m b w)):=by
  induction w generalizing a b m with
  | zero=>simp only [equalLoop,rows,view,decide_true,Bool.and_true]
  | succ w ih=>
    let next_:=rows 0 m (equalColumn a b s)
    obtain ⟨at_,old⟩:=equal_column a b s m
    have left_:view next_ (a+1) w=view m (a+1) w:=by
      apply view_congr
      intro i hi
      exact old _ (by omega)
    have right_:view next_ (b+1) w=view m (b+1) w:=by
      apply view_congr
      intro i hi
      exact old _ (by omega)
    rw [equalLoop,rows_append,ih (a+1) (b+1) next_ (by omega) (by omega),left_,right_]
    change (next_ s && _)=(m s && _)
    rw [show next_ s=(m s && (m a==m b)) from at_]
    have eq_:(m a==m b)=decide (m a=m b):=by cases m a <;> cases m b <;> rfl
    simp only [view,List.cons.injEq,eq_]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def equalRows (w a b s:ℕ):List Row:=gate 0 0 s (fun _ _=>true)::equalLoop w a b s

theorem equal_old (w a b s:ℕ) (m:ℤ→Bool) (ha:a+w≤s) (hb:b+w≤s)
    (j:ℕ) (hj:j<s):rows 0 m (equalRows w a b s) j=m j:=by
  rw [equalRows,rows,equal_loop_old w a b s _ ha hb j hj]
  simp only [gate_value,if_neg (by omega : (j:ℤ)≠s)]

theorem equal_value (w a b s:ℕ) (m:ℤ→Bool) (ha:a+w≤s) (hb:b+w≤s):
    rows 0 m (equalRows w a b s) s=decide (view m a w=view m b w):=by
  let start:=writeRow 0 m (gate 0 0 s (fun _ _=>true))
  have old (j:ℕ) (hj:j<s):start j=m j:=by
    simp only [start,gate_value,if_neg (by omega : (j:ℤ)≠s)]
  have left_:view start a w=view m a w:=by
    apply view_congr;intro i hi;exact old _ (by omega)
  have right_:view start b w=view m b w:=by
    apply view_congr;intro i hi;exact old _ (by omega)
  have flag:start s=true:=by simp [start,gate_value]
  change rows 0 start (equalLoop w a b s) s=_
  rw [equal_loop_value w a b s start ha hb,left_,right_,flag,Bool.true_and]

#print axioms equal_value
end Paper7.NativeBinary
