import Paper7.OrdinaryMenuOracleExchange
import Paper7.OrdinaryMenuZeroRegisters

/-! Submit the true address on the physical oracle port. On return the
same suspended work file contains exactly the answer to that address. -/
namespace Paper7.OrdinaryMenuPublic.OracleHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized
open NativeDfsControl NativeDfsControl.Exchange Scratch.Map Sequential OracleHeader
abbrev queryFrame (k:ℕ) (p:QueryReturn.PC) (b:Bool) (x y:Bits):=large k (QueryReturn.frame p b x y [] 0 0 0)
private theorem realHead (p:QueryReturn.PC) (b:Bool) (x y:Bits):
    (QueryReturn.frame p b x y [] 0 0 0).head=fun _=>0:=by
  funext i;fin_cases i <;>rfl
private theorem realMedia (p:QueryReturn.PC) (b:Bool) (x y:Bits):
    (QueryReturn.frame p b x y [] 0 0 0).tape=atHome x y:=by
  funext i z h
  fin_cases i
  · exact output_cells x z h
  · exact output_cells y z h
  · exact (output_cells [] z h).trans (Controller.free_cell z h)
private theorem queryHead (k:ℕ) (p:QueryReturn.PC) (b:Bool) (x y:Bits):
    (queryFrame k p b x y).head=fun _=>0:=by
  funext i
  change (find i).elim 0 (QueryReturn.frame p b x y [] 0 0 0).head=0
  rw [realHead];cases find i <;>rfl
private theorem queryMedia (k:ℕ) (p:QueryReturn.PC) (b:Bool) (x y:Bits):
    (queryFrame k p b x y).tape=filePair x y:=by
  apply Eq.trans _ (large_tape k stamp x y)
  funext i z h
  simp only [queryFrame,large,Placement.fill,ports,Placement.Layout.refl,realMedia]
  rfl

variable (D:ReductionLanguages.Decider) (o:Fin D.k) (A:Relativized.Word→Bool)
theorem submit (elapsed:ℕ) (a:Saved₁ D o) (b:Saved₂) (c:Saved₃) (data_ q:Bits):
    let x:=record (false::false::data_)
    let state':=record (true::A q::data_)
    ∃t≤5*q.length+10,∃c':Saved₃,
      (device D o).execute A elapsed (site D o a b c submitCall blank x (record q)) t=
        site D o (fun _=>false) (fun _=>false) c' 0 blank state' []:=by
  let x:=record (false::false::data_)
  let y:=record q
  let file:=record (true::A q::data_)
  let C:=pad₂ D o b (pad₁ D o a (start_ D.k submitCall blank x y))
  let I:=last_ D o
  let R:=callee D.k
  let X:=queryFrame D.k 0 false x y
  let Y:=queryFrame D.k 9 (A q) file []
  have begin_:Subroutine.enter I C=X:=by
    apply ReductionLanguages.config_ext
    · rfl
    · exact (heads D.k submitCall blank x y).trans (queryHead D.k 0 false x y).symm
    · exact (tapes D.k submitCall blank x y).trans (queryMedia D.k 0 false x y).symm
  have sep:((ports D.k).slot QueryReturn.device.port).val≠0:=by change (1:ℕ)≠0;decide
  have travel:R.execute A (elapsed+1) (Subroutine.enter I C) (5*q.length+8)=Y:=by
    rw [begin_]
    exact (Placed.execute_fill (ports D.k) QueryReturn.device sep (quiet D.k 11) A _ _ _).trans
      (congrArg (large D.k) (QueryReturn.callback A (elapsed+1) data_ q))
  have call_:I.calling C.register=true:=by
    change (registers false (registers false (pose submitCall blank) a) b)
      (leftRef (q:=19+q₁ D o+1) (r:=7) (leftRef (q:=19) (r:=q₁ D o) (bit submitCall)))=true
    rw [registers_left,registers_left,mode];rfl
  have end_:R.command (R.execute A (elapsed+1) (Subroutine.enter I C) (5*q.length+8))=.halt:=by
    rw [travel]
    apply (Placed.stopped (ports D.k) QueryReturn.device sep Y).mpr
    change QueryReturn.device.command (Placement.restrict (ports D.k) (.refl 2)
      (Placement.fill (ports D.k) (.refl 2) (quiet D.k 11) (QueryReturn.frame 9 (A q) file [] [] 0 0 0)))=.halt
    rw [Placement.restrict_fill];exact QueryReturn.stop (A q) file
  obtain ⟨t,ht,reached⟩:=Returning.through I (caller D o) (header D o) (leftRef (leftRef (bit accept)))
    R A elapsed (5*q.length+8) c C (inactive₂ D o a b submitCall blank x y (by decide)
      (by decide) (by decide) (by decide)) call_ end_
  rw [travel] at reached
  have back:Subroutine.leave I C.register Y=
      pad₂ D o (fun _=>false) (pad₁ D o (fun _=>false) (start_ D.k 0 blank file [])):=by
    apply ReductionLanguages.config_ext
    · funext i
      simp only [Subroutine.leave,I,last_,pad₂,pad₁,leftState,register,clear_nested]
    · exact (queryHead D.k 9 (A q) file []).trans (heads D.k 0 blank file []).symm
    · exact (queryMedia D.k 9 (A q) file []).trans (tapes D.k 0 blank file []).symm
  exact ⟨t,by omega,Y.register,reached.trans (congrArg (leftState Y.register) back)⟩
end Paper7.OrdinaryMenuPublic.OracleHost
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.submit
