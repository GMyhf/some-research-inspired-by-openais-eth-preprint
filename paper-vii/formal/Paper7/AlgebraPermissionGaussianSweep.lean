import Paper7.AlgebraPermissionGaussianAdvance
import Paper7.AlgebraPermissionGaussianFinish

/-! All pivot rounds share a single execution. Induction on the
remaining dimension proves the exact PermissionGaussianFinish.signed source determinant on
surviving paths and the zero output on every singular path. -/
set_option maxHeartbeats 2200000
namespace Paper7.PermissionGaussianSweep
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRun PermissionGaussianStep PermissionGaussianWidth
  PermissionGaussianOffsets PermissionGaussianTables PermissionGaussianStageStatus PermissionGaussianStagePivot
  PermissionGaussianPhysicalCells PermissionGaussianFinish PermissionGaussianStages

def code_ (k N one n s:ℕ):List Row:=PermissionGaussianStages.code_ k N one n s++
  PermissionGaussianFinish.code_ (k+1) (close (k+1) N n s)
def emit (k N one n s:Term u):Family u:=let w:=k.plus (.constant 1);let last_:=s.plus (n.times (strideT w N))
  .seq (PermissionGaussianStages.emit k N one n s) (PermissionGaussianFinish.emit w last_)

theorem printed (k N one n s:Term u) (v:Fin u→ℕ):(emit k N one n s).rows v=
    code_ (k.eval v) (N.eval v) (one.eval v) (n.eval v) (s.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianStages.printed,PermissionGaussianFinish.printed,Term.plus,
    Term.times_value,Term.eval,Bin.eval,stride_eval,code_,close]

theorem firstRound (k N one n s:ℕ):code_ k N one (n+1) s=
    PermissionGaussianStage.code_ k N n s one++code_ k N one n (s+stride (k+1) N):=by
  simp only [code_,PermissionGaussianStages.code_,List.append_assoc,next_]

theorem stopped (k N one n s:ℕ) (m:ℤ→Bool) (dim:n≤N) (ho:one+(k+1)≤s) (off:m (live (k+1) s)=false):
    view (rows 0 m (code_ k N one n s)) (output (k+1) (close (k+1) N n s)) (k+1)=encode (k+1) (0:Word (k+1)):=by
  induction n generalizing s m with
  | zero=>simpa [code_,PermissionGaussianStages.code_,close] using dead (k+1) s m off
  | succ n ih=>
    let w:=k+1;let d:=s+stride w N;let R:=final_ k N n s one m
    have flag:=(facts k N n s one dim ho m).2.2.1
    have z:R (live w d)=false:=by simpa only [off,Bool.false_and] using flag
    rw [firstRound,rows_append,executed,←next_]
    apply ih d R (by omega) (ho.trans (Nat.le_add_right ..)) z

theorem running (W N one n s:ℕ) (m:ℤ→Bool) (dim:n≤N) (ho:one+(bits W+1)≤s)
    (V:Table n) (den:ℤ) (nz:den≠0) (safe_:Safe W n V den)
    (src:Holds (bits W+1) (matrix (bits W+1) s) m (get V))
    (prev:view m s (bits W+1)=encode (bits W+1) (den:Word (bits W+1))) (act:m (live (bits W+1) s)=true):
    let k:=bits W;let w:=k+1
    view (rows 0 m (code_ k N one n s)) (output w (close w N n s)) w=
      encode w (PermissionGaussianFinish.signed (m (odd w s)) (PermissionGaussianRun.run n V den).1:Word w):=by
  let k:=bits W;let w:=k+1
  induction n generalizing s den m with
  | zero=>simpa only [code_,PermissionGaussianStages.code_,close,Nat.zero_mul,Nat.add_zero,List.nil_append,PermissionGaussianRun.run] using active w s m act den prev
  | succ n ih=>
    let d:=s+stride w N;let A:=get V;let R:=final_ k N n s one m
    change view (rows 0 m (code_ k N one (n+1) s)) (output w (close w N (n+1) s)) w=_
    rw [firstRound,rows_append,executed,←next_]
    have follow:one+w≤d:=ho.trans (Nat.le_add_right ..)
    have sel (i:Fin (n+1)):(A i 0).natAbs<2^k:=limit (safe_.2.1 i 0) (by unfold k bits;omega)
    cases pick:pivotRow (get V) with
    | none=>
      have found:=(picked k N n s dim A m sel src).1
      have f:=(facts k N n s one dim ho m).2.2.1
      have flag:R (live w d)=false:=by rw [show R (live w d)=_ from f,found];simp [A,pick]
      have z:=stopped k N one n d R (by omega) follow flag
      apply z.trans
      simp [PermissionGaussianRun.run,pick,PermissionGaussianFinish.signed,k]
    | some r=>
      let B:=moved A r;have yes:=PermissionGaussianAdvance.advance W N n s one dim ho m V den nz safe_ src prev act r pick
      obtain ⟨tab,word,on_,par⟩:=yes
      have hp:B 0 0≠0:=by rw [show B 0 0=A r 0 from leading ..];exact some_row pick
      have rr:=ih d R (by omega) follow (pack (step B den)) (B 0 0) hp (safe_.2.2 r pick).2 (by rw [get_pack];exact tab) word on_
      apply rr.trans
      change encode w (PermissionGaussianFinish.signed (R (odd w d)) _ :Word w)=_
      rw [show R (odd w d)=_ from par,swap_sign]
      simp only [PermissionGaussianRun.run,pick];rfl

#print axioms stopped
#print axioms running
end Paper7.PermissionGaussianSweep
