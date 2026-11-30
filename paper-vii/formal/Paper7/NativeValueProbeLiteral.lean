import Paper7.NativeValueProbeRaised
import Paper7.NativeJetLiteral
import Paper7.NativeJetArrayFile

/-! The original affine row contributes its complete ring word when
its independent row bit is one, and its exact complement otherwise. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeLiteral
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles NativeDfsLagrange.Original NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionModulusSchedule PermissionJetRingRegisters
attribute [local irreducible] Prints PermissionModulusLift.lifted
set_option maxHeartbeats 500000
variable {α:Type} (s w ell:α→ℕ) (value:(a:α)→Element (s a) (w a) (ell a)) (flag:α→Bool)
theorem computed (src:α→Files.Word) (width:Prints src (fun a=>tally (w a))) (height:Prints src (fun a=>tally (ell a)))
    (deg_:Prints src (fun a=>tally (degree (s a)))) (bit:Prints src (fun a=>[flag a]))
    (data:Prints src (fun a=>block (s a) (w a) (ell a) (value a))):
    Prints src (fun a=>block (s a) (w a) (ell a) (if flag a then value a else 1-value a)):=by
  let v:=fun a=>![w a,ell a,degree (s a)]
  let S:=NativeJetStore.sizeT (Term.var (k:=3) 0) (.var 1) (.var 2)
  let C:=S.plus (.constant 1)
  let F:=NativeJetLiteral.codeT true (.var 0) (.var 1) (.var 2) (.constant 1) (.constant 0) (.constant 1) C
  let xs:=fun a=>[flag a]++block (s a) (w a) (ell a) (value a)
  have dims (i:Fin 3):Prints src (fun a=>tally (v a i)):=by fin_cases i;exact width;exact height;exact deg_
  have bytes:=frame src (by decide:3≤252) v xs dims (bit.append data)
  obtain ⟨D,o,f,A,e,clk,written⟩:=PermissionExposedSliceFile.ordinary F (by decide:3≤252) (.constant 1) S
  apply bytes.raw clk;intro a;apply (written (v a) (xs a)).trans
  let h:=real_degree (s a);let hm:=PermissionModulusLift.monic (s a);let f:=PermissionModulusLift.lifted (s a)
  let n:=n0 (s a);let sz:=NativeJetStore.size (w a) (ell a) (n+1)
  let m:=memory (xs a);let x:=value a;let d:=degree (s a)
  have dEq:d=n+1:=dim (s a)
  have word_:view m 1 sz=PermissionCoordinateInput.xBlock (w a) (ell a) (n+1) (array f hm h x):=by
    let raw:=block (s a) (w a) (ell a) x
    have full:=memory_view (xs a)
    have tail_:= (view_split m 0 [flag a] raw full).2
    have len:raw.length=sz:=by change (block (s a) (w a) (ell a) x).length=sz;rw [NativeDfsLeaf.RingFiles.width,← show d=degree (s a) from rfl,dEq];unfold sz NativeJetStore.size;ring
    change view m 1 raw.length=raw at tail_;rw [len] at tail_
    apply tail_.trans;change PermissionCoordinateInput.xBlock _ _ d _=_;rw [dEq]
  have present:=NativeDfsLagrange.block_input f hm h m 1 x word_
  have val_:=NativeJetLiteral.value f hm h true m 1 0 1 (sz+1) x (by change 1+sz≤sz+1+1;omega) (by omega) (by change 1+sz≤sz+1+1;omega) present
  have flag_:m 0=flag a:=by change ((xs a)[0]?).getD false=flag a;rfl
  dsimp only at val_
  have same_:m (↑(0:ℕ):ℤ)=flag a:=flag_
  rw [same_] at val_
  have got:=NativeJetArrayFile.represented f hm h _ 1 _ val_.2
  change view (Interpreter.rows 0 m ((NativeJetLiteral.codeT true _ _ _ _ _ _ C).rows (v a))) 1 (S.eval (v a))=_
  rw [NativeJetLiteral.printed]
  have ls:S.eval (v a)=sz:=by simp only [S,NativeJetStore.sizeT,Term.times_value];change NativeJetStore.size (w a) (ell a) d=sz;rw [dEq]
  have bound:C.eval (v a)=sz+1:=by change S.eval (v a)+1=_;rw [ls]
  rw [bound,ls];change view (Interpreter.rows 0 m (NativeJetLiteral.code true (w a) (ell a) d 1 0 1 (sz+1))) 1 sz=
    PermissionCoordinateInput.xBlock _ _ d _
  rw [dEq];exact got
end Paper7.NativeValueOracle.ProbeLiteral
#print axioms Paper7.NativeValueOracle.ProbeLiteral.computed
