import Paper7.OrdinaryMenuOracleSegments

/-! After a local call the second physical subroutine sweeps the returned
word onto tape zero, empties tape one and returns every head to zero.
Accept and reject are read from the actual joined machine's halt state. -/
namespace Paper7.OrdinaryMenuPublic.OracleHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized
open NativeDfsControl NativeDfsControl.Exchange Scratch.Map Sequential OracleHeader
variable (D:ReductionLanguages.Decider) (o:Fin D.k)
theorem inactive₁ (a:Saved₁ D o) (p:Phase) (v:Flags) (x y:Bits)
    (lo:10≤p.val) (nl:localCall≠p) (nq:queryCall≠p):
    (plain D o).table[code (read (pad₁ D o a (start_ D.k p v x y)))]=none:=by
  apply Subroutine.caller_stopped
  · exact stop D.k p v x y lo
  · simp only [first,register,mode,decide_eq_false nl,decide_eq_false nq,Bool.or_self]
theorem inactive₂ (a:Saved₁ D o) (b:Saved₂) (p:Phase) (v:Flags) (x y:Bits)
    (lo:10≤p.val) (nl:localCall≠p) (nq:queryCall≠p) (ne:exchangeCall≠p):
    (caller D o).table[code (read (pad₂ D o b (pad₁ D o a (start_ D.k p v x y))))]=none:=by
  apply Subroutine.caller_stopped
  · exact inactive₁ D o a p v x y lo nl nq
  · change (registers false (pose p v) a) (leftRef (bit exchangeCall))=false
    rw [registers_left,mode,decide_eq_false ne]

theorem exchange (A:Relativized.Word→Bool) (elapsed:ℕ) (a:Saved₁ D o) (b:Saved₂) (c:Saved₃)
    (x:Bits) (flag:Bool) (w:Bits):
    let y:=record (flag::w)
    ∃t≤sweepTime x y+4,∃b':Saved₂,
      (device D o).execute A elapsed (site D o a b c exchangeCall blank x y) t=
        site D o (fun _=>false) b' c 0 blank y []:=by
  let y:=record (flag::w)
  let C:=pad₁ D o a (start_ D.k exchangeCall blank x y)
  let R:=Controller.host D.k
  let I:=second D o
  let X:=Controller.stage D.k stamp x y
  let Y:=Controller.stage D.k (verdict flag) y []
  have begin_:Subroutine.enter I C=X:=by
    apply ReductionLanguages.config_ext
    · rfl
    · exact (heads D.k exchangeCall blank x y).trans (large_head D.k stamp x y).symm
    · exact (tapes D.k exchangeCall blank x y).trans (large_tape D.k stamp x y).symm
  have travel:run R (Subroutine.enter I C) (sweepTime x y+2)=Y:=by
    rw [begin_]
    exact (Placement.run_fill (ports D.k) (.refl 2) real (quiet D.k 7) _ _).trans
      (congrArg (large D.k) (all_moved x flag w))
  have call_:I.calling C.register=true:=by
    change (registers false (pose exchangeCall blank) a) (leftRef (bit exchangeCall))=true
    rw [registers_left,mode];rfl
  have end_:R.table[code (read (run R (Subroutine.enter I C) (sweepTime x y+2)))]=none:=by
    rw [travel];exact Controller.placed_stop D.k flag y []
  obtain ⟨u,hu,reached⟩:=Subroutine.invocation I (plain D o) R b C (sweepTime x y+2)
    (inactive₁ D o a exchangeCall blank x y (by decide) (by decide) (by decide)) call_ end_
  rw [travel] at reached
  have back:Subroutine.leave I C.register Y=pad₁ D o (fun _=>false) (start_ D.k 0 blank y []):=by
    apply ReductionLanguages.config_ext
    · rfl
    · exact (large_head D.k (verdict flag) y []).trans (heads D.k 0 blank y []).symm
    · exact (large_tape D.k (verdict flag) y []).trans (tapes D.k 0 blank y []).symm
  obtain ⟨t,ht,arrive⟩:=Returning.prefix_run (last_ D o) (caller D o) (header D o)
    (leftRef (leftRef (bit accept))) (callee D.k) A elapsed u c (pad₂ D o b C)
  exact ⟨t,by change t≤sweepTime x y+4;omega,Y.register,arrive.trans
    (congrArg (leftState c) (reached.trans (congrArg (leftState Y.register) back)))⟩

theorem terminal (a:Saved₁ D o) (b:Saved₂) (c:Saved₃) (ans:Bool) (tail_:Bits):
    let v:Flags:=(false,true,ans)
    let p:=operation v
    let C:=site D o a b c p v (record (false::true::ans::tail_)) []
    (device D o).command C=.halt ∧ C.register (device D o).accept=ans:=by
  dsimp only
  let p:=operation (false,true,ans)
  let v:Flags:=(false,true,ans)
  let x:=record (false::true::ans::tail_)
  constructor
  · apply Returning.left_stopped
    · exact inactive₂ D o a b p v x [] (by cases ans <;> decide)
        (by cases ans <;> decide) (by cases ans <;> decide) (by cases ans <;> decide)
    · change (registers false (registers false (pose p v) a) b) (leftRef (q:=19+q₁ D o+1) (r:=7) (leftRef (q:=19) (r:=q₁ D o) (bit submitCall)))=false
      rw [registers_left,registers_left,mode]
      cases ans <;>rfl
  · change (registers false (registers false (registers false (pose p v) a) b) c)
      (leftRef (q:=19+q₁ D o+1+7+1) (r:=11) (leftRef (q:=19+q₁ D o+1) (r:=7) (leftRef (q:=19) (r:=q₁ D o) (bit accept))))=ans
    rw [registers_left,registers_left,registers_left,mode]
    cases ans <;>rfl
end Paper7.OrdinaryMenuPublic.OracleHost
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.exchange
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.terminal
