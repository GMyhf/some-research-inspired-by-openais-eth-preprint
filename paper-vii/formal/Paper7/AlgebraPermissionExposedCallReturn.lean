import Paper7.AlgebraPermissionExposedFreshWindow
import Paper7.AlgebraPermissionExposedEarlyFile

/-! Execute a fixed postprocessor on the newly prepared file and
physically return its true answer to address zero. The file size may
depend on surrounding parameters that the callee never receives. -/
namespace Paper7.PermissionExposedCallReturn
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
def expansion (F:Family k) (p:Fin k→Term d):Family d:=Family.Window.place F p (.constant 0)
def params (d:ℕ):Fin d→Term d:=Term.var
theorem identity_ (v:Fin d→ℕ):Family.Window.args (params d) v=v:=rfl
def program (F:Family k) (p:Fin k→Term d) (a w:Term k) (len base:Term d):Family d:=
  let x:=Family.Window.term p a;let width:=Family.Window.term p w
  .seq (PermissionExposedFreshWindow.program (expansion F p) len (x.plus width) (params d) base)
    (copyTemplate width (base.plus x) (.constant 0))

theorem computed (F:Family k) (p:Fin k→Term d) (a w:Term k) (len base:Term d) (v:Fin d→ℕ)
    (state:ℤ→Bool) (xs:List Bool) (lv:len.eval v=xs.length) (original:view state (base.eval v) xs.length=xs)
    (clear:w.eval (Family.Window.args p v)≤base.eval v+a.eval (Family.Window.args p v)):
    let q:=Family.Window.args p v
    view (rows 0 state ((program F p a w len base).rows v)) 0 (w.eval q)=view (rows 0 (memory xs) (F.rows q)) (a.eval q) (w.eval q):=by
  let q:=Family.Window.args p v;let x:=Family.Window.term p a;let width:=Family.Window.term p w
  let P:=PermissionExposedFreshWindow.program (expansion F p) len (x.plus width) (params d) base
  let mem:=rows 0 state (P.rows v);let old:=memory xs
  have xv:x.eval v=a.eval q:=Family.Window.term_value .. 
  have wv:width.eval v=w.eval q:=Family.Window.term_value ..
  obtain ⟨_,real⟩:=PermissionExposedFreshWindow.evaluated (expansion F p) len (x.plus width) (params d) base v state xs
    (by rw [identity_];exact lv) original
  rw [identity_] at real
  have inner:=Family.Window.run_exact F p (.constant 0) v old old (fun j=>by change old (0+j:ℕ)=old j;rw [Nat.zero_add])
  have range_:view mem (base.eval v+x.eval v) (w.eval q)=view (rows 0 old (F.rows q)) (a.eval q) (w.eval q):=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    have read:=real (x.eval v+i.val) (by change _<x.eval v+width.eval v;rw [wv];exact Nat.add_lt_add_left i.isLt _)
    have next_:=inner.1 (x.eval v+i.val)
    change rows 0 old ((expansion F p).rows v) (0+(x.eval v+i.val):ℕ)=_ at next_
    rw [Nat.zero_add] at next_
    rw [Nat.add_assoc,xv]
    simpa only [xv] using read.trans next_
  dsimp only;rw [program,Family.rows,rows_append,copy_template,wv]
  change view (rows 0 mem (copyRows (w.eval q) (base.eval v+x.eval v) 0)) 0 _=_
  exact (copy_value (w.eval q) _ 0 mem (Or.inr (by rw [xv,Nat.zero_add];exact clear))).trans range_
#print axioms computed
end Paper7.PermissionExposedCallReturn
