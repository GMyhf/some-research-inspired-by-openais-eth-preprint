import Paper7.AlgebraPermissionDivisionSelect

/-! One fully addressed restoring-division stage. The old quotient,
old remainder, divisor, and next dividend bit are read from real cells. -/
namespace Paper7.PermissionDivisionPhase
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionArithmetic PermissionDivisionBits
def sel (w d:ℕ):=d+w+1
def sub (w d:ℕ):=PermissionDivisionSelect.dest (sel w d)+w
def rem (w d:ℕ):=sub w d+w
def temp (w d:ℕ):=sub w d+2*w
def quo (w d:ℕ):=temp w d+4
def stride (w:ℕ):=5*w+10

def code_ (w b x q r d:ℕ):List Row:=
  pushRows w r x d++PermissionDivisionSelect.rows_ w d b (sel w d)++
    subRows w d (PermissionDivisionSelect.dest (sel w d)) (sub w d) (temp w d)++
    pushRows w q (PermissionDivisionSelect.mark (sel w d)) (quo w d)

theorem lower (w b x q r d:ℕ) (m:ℤ→Bool) (hb:b+w≤d) (j:ℕ) (hj:j<d):
    rows 0 m (code_ w b x q r d) j=m j:=by
  simp only [code_,rows_append]
  rw [push_old _ _ _ _ _ _ (by unfold quo temp sub PermissionDivisionSelect.dest sel;omega),
    sub_old _ _ _ _ _ _ (by unfold sub PermissionDivisionSelect.dest sel;omega) (by rfl)
      j (by unfold sub PermissionDivisionSelect.dest sel;omega),
    PermissionDivisionSelect.before _ _ _ _ _ (by unfold sel;omega) (by unfold sel;omega) j (by unfold sel;omega),
    push_old _ _ _ _ _ _ hj]

theorem subtract (w a b d s z y:ℕ) (m:ℤ→Bool) (ha:a+w≤d) (hb:b+w≤d) (hs:d+2*w≤s)
    (hy:y<2^w) (hz:y≤z) (av:view m a w=BitStream.low w z []) (bv:view m b w=BitStream.low w y []):
    view (rows 0 m (subRows w a b d s)) (d+w) w=BitStream.low w (z-y) []:=by
  rw [sub_value w a b d s z y m ha hb hs hy av bv,show z+(2^w-1-y)+1=(z-y)+2^w by omega,
    ←low_mod w ((z-y)+2^w),Nat.add_mod_right,low_mod]

theorem value (w b x q r d u y:ℕ) (m:ℤ→Bool) (hb:b+w≤d) (hq:q+w≤d) (hr:r+w≤d)
    (hx:x<d) (hy:0<y) (yw:y<2^w) (uw:Nat.bit (m x) u<2^w)
    (bv:view m b w=BitStream.low w y []) (qv:view m q w=BitStream.low w (u/y) [])
    (rv:view m r w=BitStream.low w (u%y) []):
    let R:=rows 0 m (code_ w b x q r d)
    view R (quo w d) w=BitStream.low w ((Nat.bit (m x) u)/y) [] ∧
      view R (rem w d) w=BitStream.low w ((Nat.bit (m x) u)%y) []:=by
  let S:=sel w d;let B:=PermissionDivisionSelect.dest S;let F:=PermissionDivisionSelect.mark S
  let D:=sub w d;let T:=temp w d;let Q:=quo w d
  let m₁:=rows 0 m (pushRows w r x d)
  let m₂:=rows 0 m₁ (PermissionDivisionSelect.rows_ w d b S)
  let m₃:=rows 0 m₂ (subRows w d B D T)
  let m₄:=rows 0 m₃ (pushRows w q F Q)
  let z:=Nat.bit (m x) (u%y);let h:=hit z y;let v:=if h then y else 0
  have old₁ (j:ℕ) (hj:j<d):m₁ j=m j:=push_old w r x d m j hj
  have da:d+w≤S:=by dsimp [S,sel];omega
  have ba:b+w≤S:=by dsimp [S,sel];omega
  have old₂ (j:ℕ) (hj:j<S):m₂ j=m₁ j:=PermissionDivisionSelect.before w d b S m₁ da ba j hj
  have d0:d+w≤D:=by dsimp [D,sub,PermissionDivisionSelect.dest,sel];omega
  have b0:B+w≤D:=le_rfl
  have f0:F<D:=by dsimp [F,S,D,sub,PermissionDivisionSelect.mark,PermissionDivisionSelect.dest,sel];omega
  have f1:F<Q:=by dsimp [F,S,Q,quo,temp,sub,PermissionDivisionSelect.mark,PermissionDivisionSelect.dest,sel];omega
  have q0:q+w≤Q:=by dsimp [Q,quo,temp,sub,PermissionDivisionSelect.dest,sel];omega
  have old₃ (j:ℕ) (hj:j<D):m₃ j=m₂ j:=sub_old w d B D T m₂ d0 le_rfl j hj
  have old₄ (j:ℕ) (hj:j<Q):m₄ j=m₃ j:=push_old _ _ _ _ _ j hj
  have zv:view m₁ d w=BitStream.low w z []:=push_value w r x d _ m hr hx rv
  have yv:view m₁ b w=BitStream.low w y []:=(below_view m m₁ d b w old₁ hb).trans bv
  have zw:z<2^w:=(small u y (m x)).trans_lt uw
  have picked:=PermissionDivisionSelect.value w d b S z y m₁ da ba zw yw zv yv
  have vsmall:v<2^w:=by dsimp [v];split <;> omega
  have vle:v≤z:=by dsimp [v,h,hit];split <;> simp_all
  have data:view m₂ d w=BitStream.low w z []:=(below_view m₁ m₂ S d w old₂ da).trans zv
  have out:view m₃ (D+w) w=BitStream.low w (z-v) []:=subtract w d B D T z v m₂ d0 b0 le_rfl vsmall vle data picked.2
  have flag:m₃ F=h:=(old₃ F f0).trans picked.1
  have qprev:view m₃ q w=BitStream.low w (u/y) []:=
    (below_view m₂ m₃ D q w old₃ (by omega)).trans
      ((below_view m₁ m₂ S q w old₂ (by omega)).trans ((below_view m m₁ d q w old₁ hq).trans qv))
  have qout:=push_value w q F Q (u/y) m₃ q0 f1 qprev
  rw [flag] at qout
  have era:=phase u y (m x) hy
  simp only [code_,rows_append]
  change view m₄ Q w=_ ∧ view m₄ (D+w) w=_
  refine ⟨qout.trans (congrArg (fun k=>BitStream.low w k []) era.1.symm),?_⟩
  exact (below_view m₃ m₄ Q (D+w) w old₄ (by dsimp [Q,quo,temp,D];omega)).trans
    (out.trans (congrArg (fun k=>BitStream.low w k []) era.2.symm))

#print axioms lower
#print axioms value
end Paper7.PermissionDivisionPhase
