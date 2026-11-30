import Paper7.AlgebraPermissionGaussianBootWords
import Paper7.NativeBinarySubview

/-! Accept the matrix file itself, starting at physical address zero.
The common boot copies its full row-major payload into the working
register bank and emits all public constants internally. -/
namespace Paper7.PermissionGaussianBoot
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianTables PermissionGaussianOffsets PermissionGaussianBootWords
  PermissionGaussianRectangle

def file (w:ℕ) (Z:ZSquare N):List Bool:=PermissionCoordinateInput.xBlock w N N (fun i j=>(ints Z i j:Word w))

theorem length (w:ℕ) (Z:ZSquare N):(file w Z).length=cap w N:=by
  simp only [file,PermissionCoordinateInput.xBlock,PermissionCoordinateInput.bytes,cap,Nat.mul_comm (N*N) w]

theorem entries (w:ℕ) (Z:ZSquare N):Holds w 0 (memory (file w Z)) Z:=by
  intro i j
  let f (z:ℕ):Word w:=(ints Z (z/N) (z%N):Word w)
  have h:=PermissionCoordinateInput.field w (N*N) 0 (i.val*N+j.val) f (memory (file w Z))
    (PermissionCoordinateGrid.address_lt _ _ _ _ i.isLt j.isLt) (memory_view (file w Z))
  obtain ⟨a,b⟩:=PermissionCoordinateInput.digits i j N j.isLt
  simpa only [f,a,b,at_] using h

def code_ (w N:ℕ):List Row:=PermissionGaussianBootWords.init w N++copyRows (cap w N) 0 (matrix w (start w N))
def emit (w N:Term u):Family u:=.seq (PermissionGaussianBootWords.emit w N)
  (copyTemplate (capT w N) (.constant 0) (matrixT w (startT w N)))

theorem printed (w N:Term u) (v:Fin u→ℕ):(emit w N).rows v=code_ (w.eval v) (N.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianBootWords.printed,copy_template,capT,matrixT,liveT,startT,oneT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,code_,cap,matrix,start,PermissionGaussianBootWords.one]

theorem result (w:ℕ) (Z:ZSquare N) (m:ℤ→Bool) (raw:Holds w 0 m Z):
    let o:=PermissionGaussianBootWords.one w N;let s:=start w N;let R:=rows 0 m (code_ w N)
    Holds w (matrix w s) R Z ∧ view R o w=encode w (1:Word w) ∧ view R s w=encode w (1:Word w) ∧
      R (live w s)=true ∧ R (odd w s)=false:=by
  let c:=cap w N;let o:=PermissionGaussianBootWords.one w N;let s:=start w N;let dest:=matrix w s
  let b:=rows 0 m (PermissionGaussianBootWords.init w N);let R:=rows 0 b (copyRows c 0 dest)
  obtain ⟨pres,ow,sw,flag,par⟩:=PermissionGaussianBootWords.result w N m
  have cut:c≤dest:=by unfold c dest s matrix start PermissionGaussianBootWords.one;omega
  have old (j:ℕ) (hj:j<dest):R j=b j:=copy_other _ _ _ _ _ (.inl hj)
  have copy_:view R dest c=view b 0 c:=copy_value c 0 dest b (.inl (by omega))
  have same:view R dest c=view m 0 c:=copy_.trans (below_view m b c 0 c pres (by omega))
  have full:Holds w dest R Z:=by
    intro i j
    have loc:w*(i.val*N+j.val)+w≤c:=by simpa only [addr,Nat.zero_add] using bounded i.isLt j.isLt w 0
    exact (subview R m dest 0 c same _ w loc).trans (raw i j)
  rw [code_,rows_append]
  exact ⟨full,(below_view b R dest o w old (by unfold dest matrix s start o;omega)).trans ow,
    (below_view b R dest s w old (by unfold dest matrix;omega)).trans sw,
    (old _ (by change live w s<dest;unfold live dest matrix;omega)).trans flag,
    (old _ (by change odd w s<dest;unfold odd dest matrix;omega)).trans par⟩

#print axioms entries
#print axioms result
end Paper7.PermissionGaussianBoot
