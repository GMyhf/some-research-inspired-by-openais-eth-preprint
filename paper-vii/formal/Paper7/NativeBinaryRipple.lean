import Paper7.NativeBinaryColumn

/-! The actual addressed row list for a ripple over two binary source
blocks. The output block follows both input blocks; only four scratch
cells are reused from column to column. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def view (m : ℤ→Bool) (a : ℕ) : ℕ→List Bool
  | 0=>[]
  | w+1=>m a::view m (a+1) w

theorem view_congr (m v : ℤ→Bool) (a w : ℕ)
    (eq : ∀i,i<w → m (a+i:ℕ)=v (a+i:ℕ)) : view m a w=view v a w := by
  induction w generalizing a with
  | zero=>rfl
  | succ w ih=>
    rw [view,view]
    congr 1
    · simpa using eq 0 (by omega)
    · apply ih
      intro i hi
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq (i+1) (by omega)

def rippleRows : ℕ→ℕ→ℕ→ℕ→ℕ→List Row
  | 0,_,_,_,_=>[]
  | w+1,a,b,d,s=>columnRows a b d s++rippleRows w (a+1) (b+1) (d+1) s

theorem ripple_length (w a b d s : ℕ) : (rippleRows w a b d s).length=5*w := by
  induction w generalizing a b d with
  | zero=>rfl
  | succ w ih=>simp only [rippleRows,List.length_append,column_length,ih];omega

theorem ripple_old (w a b d s : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s) (j : ℕ) (hj : j<d) :
    rows 0 m (rippleRows w a b d s) j=m j := by
  induction w generalizing a b d m with
  | zero=>rfl
  | succ w ih=>
    rw [rippleRows,rows_append]
    rw [ih (a+1) (b+1) (d+1) _ (by omega) (by omega) (by omega) (by omega)]
    exact (column_value a b d s m (by omega) (by omega) (by omega)).2.2 j (by omega) (by omega)

theorem ripple_value (w a b d s : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s) :
    view (rows 0 m (rippleRows w a b d s)) d w=
      BitStream.ripple w (view m a w) (view m b w) (m s) [] := by
  induction w generalizing a b d m with
  | zero=>rfl
  | succ w ih=>
    let v:=rows 0 m (columnRows a b d s)
    obtain ⟨sum,carry,old⟩:=column_value a b d s m (by omega) (by omega) (by omega)
    have left : view v (a+1) w=view m (a+1) w:=by
      apply view_congr
      intro i hi
      exact old (a+1+i) (by omega) (by omega)
    have right : view v (b+1) w=view m (b+1) w:=by
      apply view_congr
      intro i hi
      exact old (b+1+i) (by omega) (by omega)
    have head_ : rows 0 v (rippleRows w (a+1) (b+1) (d+1) s) d=v d:=
      ripple_old w (a+1) (b+1) (d+1) s v (by omega) (by omega) (by omega) d (by omega)
    rw [rippleRows,rows_append,view]
    change rows 0 v (rippleRows w (a+1) (b+1) (d+1) s) d::
      view (rows 0 v (rippleRows w (a+1) (b+1) (d+1) s)) (d+1) w=_
    rw [head_,ih (a+1) (b+1) (d+1) v (by omega) (by omega) (by omega),left,right]
    change (rows 0 m (columnRows a b d s) d)::BitStream.ripple w _ _
      (rows 0 m (columnRows a b d s) s) []=_
    rw [sum,carry]
    rfl

theorem ripple_low (w a b d s x y : ℕ) (m : ℤ→Bool) (c : Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s)
    (ax : view m a w=BitStream.low w x [])
    (by_ : view m b w=BitStream.low w y []) (cs : m s=c) :
    view (rows 0 m (rippleRows w a b d s)) d w=BitStream.low w (x+y+BitStream.digit c) [] := by
  rw [ripple_value w a b d s m ha hb hd,ax,by_,cs,BitStream.ripple_low]

theorem ripple_inside (w a b d s : ℕ)
    (ha : a+w≤d) (hb : b+w≤d) (hd : d+w≤s) :
    Inside (s+4) (rippleRows w a b d s) := by
  induction w generalizing a b d with
  | zero=>intro r hr;simp [rippleRows] at hr
  | succ w ih=>
    intro r hr
    rw [rippleRows,List.mem_append] at hr
    exact hr.elim (column_inside a b d s (by omega) (by omega) (by omega) r)
      (ih (a+1) (b+1) (d+1) (by omega) (by omega) (by omega) r)

#print axioms ripple_low
end Paper7.NativeBinary
