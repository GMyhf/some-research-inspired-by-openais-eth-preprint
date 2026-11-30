import Paper7.NativeBinaryAdd
import Paper7.NativeBinaryMask

/-! School multiplication compiled into actual addressed Boolean rows.
Read the multiplier from high to low, doubling the current binary word
and adding the masked multiplicand. All intermediate words have width w. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def acc (d w k : ℕ) := d+3*w*k

def mulRows (w : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→List Row
  | 0,_,_,d,_=>zeroRows w d
  | k+1,a,b,d,s=>
    mulRows w k a (b+1) d s++
    addRows w (acc d w k) (acc d w k) (acc d w k+w) s false++
    maskRows w a b (acc d w k+2*w)++
    addRows w (acc d w k+w) (acc d w k+2*w) (acc d w (k+1)) s false

theorem below_view (m v : ℤ→Bool) (d a w : ℕ) (old : ∀j : ℕ,j<d → v j=m j) (fit : a+w≤d) :
    view v a w=view m a w := by
  apply view_congr
  intro i hi
  exact old (a+i) (by omega)

theorem mul_old (w k a b d s : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+k≤d) (hs : acc d w k+w≤s)
    (j : ℕ) (hj : j<d) : rows 0 m (mulRows w k a b d s) j=m j := by
  induction k generalizing a b m with
  | zero=>exact map_old w _ _ d _ m j hj
  | succ k ih=>
    rw [mulRows,rows_append,rows_append,rows_append]
    rw [add_old w _ _ _ s _ false (by dsimp [acc];nlinarith) (by dsimp [acc];nlinarith) hs j (by dsimp [acc];nlinarith)]
    rw [maskRows,map_old w _ _ _ _ _ j (by dsimp [acc];nlinarith)]
    rw [add_old w _ _ _ s _ false (by omega) (by omega) (by dsimp [acc] at *;nlinarith) j (by dsimp [acc];nlinarith)]
    exact ih a (b+1) m ha (by omega) (by dsimp [acc] at *;nlinarith)

theorem mul_value (w k a b d s x y : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+k≤d) (hs : acc d w k+w≤s) (hy : y<2^k)
    (ax : view m a w=BitStream.low w x []) (by_ : view m b k=BitStream.low k y []) :
    view (rows 0 m (mulRows w k a b d s)) (acc d w k) w=BitStream.low w (x*y) [] := by
  induction k generalizing a b m y with
  | zero=>
    have z : y=0:=by simpa using hy
    subst y
    simpa [mulRows,acc] using zero_value w d m
  | succ k ih=>
    rw [view,BitStream.low] at by_
    obtain ⟨head_,tail_⟩:=List.cons.inj by_
    have half : y/2<2^k:=by rw [pow_succ] at hy;omega
    let p:=acc d w k
    let r1:=mulRows w k a (b+1) d s
    let r2:=addRows w p p (p+w) s false
    let r3:=maskRows w a b (p+2*w)
    let r4:=addRows w (p+w) (p+2*w) (acc d w (k+1)) s false
    let m1:=rows 0 m r1
    let m2:=rows 0 m1 r2
    let m3:=rows 0 m2 r3
    have cap : acc d w k+w≤s:=by dsimp [acc] at *;nlinarith
    have old1 (j : ℕ) (hj : j<d) : m1 j=m j:=mul_old w k a (b+1) d s m ha (by omega) cap j hj
    have first_ : view m1 p w=BitStream.low w (x*(y/2)) []:=ih a (b+1) (y/2) m ha (by omega) cap half ax tail_
    have double : view m2 (p+w) w=BitStream.low w (x*(y/2)+x*(y/2)) []:=by
      have h:=add_value w p p (p+w) s (x*(y/2)) (x*(y/2)) m1 false (by omega) (by omega)
        (by dsimp [p,acc] at *;nlinarith) first_ first_
      simpa only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] using h
    have old2 (j : ℕ) (hj : j<d) : m2 j=m j:=by
      have h:=add_old w p p (p+w) s m1 false (by omega) (by omega)
        (by dsimp [p,acc] at *;nlinarith) j (by dsimp [p,acc];nlinarith)
      exact h.trans (old1 j hj)
    have a2 : view m2 a w=BitStream.low w x []:=(below_view m m2 d a w old2 ha).trans ax
    have b2 : m2 b=decide (y%2=1):=(old2 b (by omega)).trans head_
    have mask_ : view m3 (p+2*w) w=BitStream.low w (if decide (y%2=1) then x else 0) []:=by
      have h:=mask_low w a b (p+2*w) x m2 (by dsimp [p,acc];nlinarith) (by dsimp [p,acc];nlinarith) a2
      rw [b2] at h
      exact h
    have double3 : view m3 (p+w) w=BitStream.low w (x*(y/2)+x*(y/2)) []:=by
      apply (below_view m2 m3 (p+2*w) (p+w) w (fun j hj=>map_old w _ _ _ _ m2 j hj) (by omega)).trans double
    have result:=add_value w (p+w) (p+2*w) (acc d w (k+1)) s
      (x*(y/2)+x*(y/2)) (if decide (y%2=1) then x else 0) m3 false
      (by dsimp [p,acc];nlinarith) (by dsimp [p,acc];nlinarith) hs double3 mask_
    simp only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] at result
    have number : x*(y/2)+x*(y/2)+(if decide (y%2=1) then x else 0)=x*y:=by
      by_cases odd : y%2=1
      · simp only [decide_eq_true odd,if_true]
        have h : y=y/2+y/2+1:=by omega
        calc
          _=x*(y/2+y/2+1):=by ring
          _=x*y:=congrArg (x*·) h.symm
      · simp only [decide_eq_false odd,Bool.false_eq_true,if_false,Nat.add_zero]
        have h : y=y/2+y/2:=by omega
        calc
          _=x*(y/2+y/2):=by ring
          _=x*y:=congrArg (x*·) h.symm
    rw [number] at result
    simpa only [mulRows,rows_append,r1,r2,r3,m1,m2,m3,p] using result

#print axioms mul_value
end Paper7.NativeBinary
