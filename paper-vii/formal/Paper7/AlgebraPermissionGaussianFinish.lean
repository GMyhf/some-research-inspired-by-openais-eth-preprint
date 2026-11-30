import Paper7.AlgebraPermissionGaussianStages

/-! Convert the final physical state back to a single signed output
word. A failed pivot forces every returned bit to zero, regardless
of subsequent scratch entries. -/
namespace Paper7.PermissionGaussianFinish
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianOffsets

def output (w s:ℕ):=PermissionGaussianNegate.end_ w (matrix w s)
def code_ (w s:ℕ):List Row:=
  let d:=matrix w s;PermissionGaussianNegate.code_ w s (odd w s) d++maskRows w (PermissionGaussianNegate.out w d) (live w s) (output w s)
def emit (w s:Term u):Family u:=let d:=matrixT w s
  .seq (PermissionGaussianNegate.emit w s (oddT w s) d)
    (maskTemplate w (PermissionGaussianNegate.oT w d) (liveT w s) (PermissionGaussianNegate.endT w d))

theorem printed (w s:Term u) (v:Fin u→ℕ):(emit w s).rows v=code_ (w.eval v) (s.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianNegate.printed,mask_template,PermissionGaussianNegate.oT,
    PermissionGaussianNegate.endT,PermissionGaussianNegate.mT,liveT,matrixT,oddT,Term.plus,Term.times_value,Term.eval,
    Bin.eval,code_,live,matrix,odd,output,PermissionGaussianNegate.end_,PermissionGaussianNegate.out,
    PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]

def signed (b:Bool) (x:ℤ):ℤ:=if b then -x else x

theorem dead (w s:ℕ) (m:ℤ→Bool) (off:m (live w s)=false):
    view (rows 0 m (code_ w s)) (output w s) w=encode w (0:Word w):=by
  let d:=matrix w s;let q:=rows 0 m (PermissionGaussianNegate.code_ w s (odd w s) d)
  have loc:live w s<d:=by unfold d matrix live;omega
  have b:q (live w s)=false:=(PermissionGaussianNegate.before _ _ _ d _ _ loc).trans off
  have e:d≤output w s:=PermissionGaussianPreserve.abs_end ..
  rw [code_,rows_append]
  change view (rows 0 q _) _ w=_
  exact (mask_zero w (PermissionGaussianNegate.out w d) (live w s) (output w s) q le_rfl (loc.trans_le e) b).trans (by simp [encode])

theorem active (w s:ℕ) (m:ℤ→Bool) (on_:m (live w s)=true) (x:ℤ)
    (den:view m s w=encode w (x:Word w)):
    view (rows 0 m (code_ w s)) (output w s) w=encode w (signed (m (odd w s)) x:Word w):=by
  let d:=matrix w s;let q:=rows 0 m (PermissionGaussianNegate.code_ w s (odd w s) d)
  have loc:live w s<d:=by unfold d matrix live;omega
  have b:q (live w s)=true:=(PermissionGaussianNegate.before _ _ _ d _ _ loc).trans on_
  have e:d≤output w s:=PermissionGaussianPreserve.abs_end ..
  have v:=PermissionGaussianNegate.word w s (odd w s) d m (x:Word w) (by unfold d matrix;omega) (by unfold d matrix odd;omega) den
  rw [code_,rows_append]
  change view (rows 0 q _) _ w=_
  apply ((mask_copy w (PermissionGaussianNegate.out w d) (live w s) (output w s) q le_rfl (loc.trans_le e) b).trans v).trans
  cases m (odd w s) <;> simp [signed]

theorem swap_sign (neg:Bool) (r:Fin (n+1)) (x:ℤ):
    signed (PermissionGaussianCommit.toggle neg (decide (r=0))) x=signed neg (PermissionGaussianRun.sign r*x):=by
  by_cases h:r=0
  · subst r;cases neg <;> simp [signed,PermissionGaussianCommit.toggle,PermissionGaussianRun.sign]
  · have a:(0:Fin (n+1))≠r:=Ne.symm h
    cases neg <;> simp [signed,PermissionGaussianCommit.toggle,PermissionGaussianRun.sign,h,a]

#print axioms dead
#print axioms active
#print axioms swap_sign
end Paper7.PermissionGaussianFinish
