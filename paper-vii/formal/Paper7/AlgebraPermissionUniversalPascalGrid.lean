import Paper7.AlgebraPermissionUniversalPascal

/-! Values at every bit block of the actual rectangular computation,
including its arbitrary pre-existing memory and all row boundaries. -/
namespace Paper7.PermissionUniversalPascal
open NativeBinary WordSimulation.MultiTape Interpreter Flat

theorem keep (m v:ℤ→Bool) (cut a w:ℕ) (same:∀q:ℕ,q<cut→v q=m q) (fits:a+w≤cut):
    view v a w=view m a w:=view_congr v m a w (fun i hi=>same _ (by omega))

theorem start_value (w C j:ℕ) (m:ℤ→Bool) (q:ℕ) (hq:q≤j):
    view (rows 0 m (start w C j)) (addr w C 0 q) (w+1)=BitStream.low (w+1) (num 0 q) []:=by
  induction j with
  | zero=>
    have z:q=0:=by omega
    subst q;simpa [start,num] using one_value w (addr w C 0 0) m
  | succ j ih=>
    rw [start,rows_append];by_cases eq:q=j+1
    · subst q;simpa [num] using one_value w (addr w C 0 (j+1)) (rows 0 m (start w C j))
    · have fit:addr w C 0 q+(w+1)≤addr w C 0 (j+1):=by rw [next];exact col _ _ _ _ _ (by omega)
      rw [keep _ _ _ _ _ (one_old w (addr w C 0 (j+1)) _) fit];exact ih (by omega)

theorem line_value (w C i j S:ℕ) (m:ℤ→Bool) (cols:j≤C) (levels:i<S)
    (prior:∀q,q≤C→view m (addr w C i q) (w+1)=BitStream.low (w+1) (num i q) [])
    (q:ℕ) (hq:q≤j):view (rows 0 m (line w C i S j)) (addr w C (i+1) q) (w+1)=BitStream.low (w+1) (num (i+1) q) []:=by
  induction j generalizing q with
  | zero=>
    have z:q=0:=by omega
    subst q;simpa [line,num] using one_value w (addr w C (i+1) 0) m
  | succ j ih=>
    rw [line,rows_append];by_cases eq:q=j+1
    · subst q
      obtain ⟨ha,hb,hd⟩:=limits w C i j S (by omega) levels
      let v:=rows 0 m (line w C i S j)
      have av:view v (addr w C i (j+1)) (w+1)=BitStream.low (w+1) (num i (j+1)) []:=
        (keep m v _ _ _ (line_old w C i j S (by omega) levels m) (before _ _ _ _ (by omega))).trans (prior _ cols)
      have bv:=ih (by omega) j le_rfl
      have add:=add_value _ _ _ _ _ _ _ v false ha hb hd av bv
      simpa only [step,v,BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero,rec] using add
    · have fit:addr w C (i+1) q+(w+1)≤addr w C (i+1) (j+1):=by rw [next];exact col _ _ _ _ _ (by omega)
      rw [keep _ _ _ _ _ (step_old w C i j S (by omega) levels _) fit];exact ih (by omega) q (by omega)

theorem grid_value (w C S i:ℕ) (m:ℤ→Bool) (depth:i≤S) (q:ℕ) (cols:q≤C):
    view (rows 0 m (grid w C S i)) (addr w C i q) (w+1)=BitStream.low (w+1) (num i q) []:=by
  induction i generalizing q with
  | zero=>exact start_value w C C m q cols
  | succ i ih=>rw [grid,rows_append];exact line_value w C i C S _ le_rfl (by omega) (ih (by omega)) q cols

#print axioms line_value
#print axioms grid_value
end Paper7.PermissionUniversalPascal
