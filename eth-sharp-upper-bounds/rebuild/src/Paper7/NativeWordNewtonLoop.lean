import Paper7.NativeWordNewtonStage

namespace Paper7.NativeWordNewton
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w u y two one zero d:Term h):Family (h+1):=
  stage w.up u.up y.up two.up one.up zero.up d.up
def loop (w u y two one zero d N:Term h):Family h:=.each N (body w u y two one zero d)
def steps (w u y two one zero d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w u y two one zero d).rows (extend v i))

theorem iterated (w u y two one zero d N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (U:Word (w.eval v))
    (uf:u.eval v+w.eval v≤y.eval v) (tf:two.eval v+w.eval v≤y.eval v)
    (of:one.eval v+w.eval v≤y.eval v) (zf:zero.eval v+w.eval v≤y.eval v)
    (yf:y.eval v+w.eval v≤d.eval v)
    (ub:view m (u.eval v) (w.eval v)=encode (w.eval v) U)
    (yb:view m (y.eval v) (w.eval v)=encode (w.eval v) 1)
    (tb:view m (two.eval v) (w.eval v)=encode (w.eval v) 2)
    (ob:view m (one.eval v) (w.eval v)=encode (w.eval v) 1)
    (zb:view m (zero.eval v) (w.eval v)=encode (w.eval v) 0)
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps w u y two one zero d v j)
    (∀i:ℕ,i<y.eval v → out i=m i) ∧
      view out (y.eval v) (w.eval v)=encode (w.eval v) (WordSimulation.newtonValue U j):=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,yb⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w u y two one zero d v j)
    have fields (a:ℕ) (fit:a+w.eval v≤y.eval v):view now a (w.eval v)=view m a (w.eval v):=
      below_view m now (y.eval v) a (w.eval v) old.1 fit
    have run_:=stage_value w.up u.up y.up two.up one.up zero.up d.up (extend v j) now
    repeat rw [Term.lifted] at run_
    have hit:=run_ U (WordSimulation.newtonValue U j) uf tf of zf yf
      ((fields _ uf).trans ub) old.2 ((fields _ tf).trans tb) ((fields _ of).trans ob) ((fields _ zf).trans zb)
    simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    exact ⟨fun i hi=>(hit.1 i hi).trans (old.1 i hi),hit.2⟩

end Paper7.NativeWordNewton
#print axioms Paper7.NativeWordNewton.iterated
