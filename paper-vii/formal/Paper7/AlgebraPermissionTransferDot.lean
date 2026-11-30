import Paper7.AlgebraPermissionGaussianBoot
import Paper7.AlgebraPermissionCoordinatePrinter

/-! A reusable true dot product over raw word arrays. All multiply and
accumulate operations run on real RAM cells and the resulting word
is copied into its requested persistent slot. -/
namespace Paper7.PermissionTransferDot
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionCoordinateSweep PermissionCoordinateBlocks PermissionCoordinateAccumulate

def code_ (w n:ℕ) (a b:ℕ→ℕ) (one dst tmp:ℕ):List Row:=
  program w tmp (fun i=>(a i,b i,one)) (List.range n)++copyRows w (spot w tmp n) dst
def emit (w n:Term u) (a b:Term (u+1)) (one dst tmp:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u)
  .seq (.seq (zeroTemplate w tmp) (.each n (stepT w.up a b one.up (PermissionCoordinatePrinter.spotT w.up tmp.up i))))
    (copyTemplate w (PermissionCoordinatePrinter.spotT w tmp n) dst)

theorem printed (w n:Term u) (a b:Term (u+1)) (one dst tmp:Term u) (v:Fin u→ℕ):
    (emit w n a b one dst tmp).rows v=code_ (w.eval v) (n.eval v)
      (fun i=>a.eval (extend v i)) (fun i=>b.eval (extend v i)) (one.eval v) (dst.eval v) (tmp.eval v):=by
  simp only [emit,Family.rows,zero_template,PermissionCoordinateAccumulate.term,copy_template,PermissionCoordinatePrinter.spotT,
    PermissionCoordinateAccumulate.strideT,Term.plus,Term.times_value,Term.eval,Term.lifted,Bin.eval,extend,Fin.lastCases_last,
    code_,program,spot,PermissionCoordinateAccumulate.stride]
  congr 2
  have h:=repeated (w.eval v) (fun i=>(a.eval (extend v i),b.eval (extend v i),one.eval v)) (tmp.eval v) id (n.eval v)
  simpa only [List.map_id_fun,id_eq,PermissionCoordinateSweep.block,spot,PermissionCoordinateAccumulate.stride] using h.symm

theorem value (w n:ℕ) (a b:ℕ→ℕ) (one dst tmp:ℕ) (m:ℤ→Bool) (x y:ℕ→Word w)
    (fa:∀ i < n,a i+w≤tmp) (fb:∀ i < n,b i+w≤tmp) (fo:one+w≤tmp) (fd:dst+w≤tmp)
    (ar:∀ i < n,view m (a i) w=encode w (x i)) (br:∀ i < n,view m (b i) w=encode w (y i)) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w n a b one dst tmp)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (((List.range n).map (fun i=>x i*y i)).sum):=by
  let A (i:ℕ):Three ℕ:=(a i,b i,one);let vals (i:ℕ):Three (Word w):=(x i,y i,1)
  let p:=rows 0 m (program w tmp A (List.range n))
  obtain ⟨saved,total⟩:=evaluate w tmp m A vals (List.range n) (by
    intro i hi;have t:=List.mem_range.mp hi;exact ⟨fa i t,fb i t,fo,ar i t,br i t,unit_⟩)
  have place:dst+w≤spot w tmp n:=fd.trans (Nat.le_add_right ..)
  rw [code_,rows_append]
  refine ⟨fun i hi=>(copy_other _ _ _ _ p (.inl hi)).trans (saved i (by omega)),?_⟩
  apply (copy_value w (spot w tmp n) dst p (.inr place)).trans
  have same:PermissionCoordinateSweep.term vals=(fun i=>x i*y i):=by funext i;simp [PermissionCoordinateSweep.term,vals]
  simpa only [List.length_range,same] using total

#print axioms printed
#print axioms value
end Paper7.PermissionTransferDot
