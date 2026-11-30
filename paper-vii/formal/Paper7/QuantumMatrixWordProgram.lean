import Paper7.QuantumPolynomialKernel
import Paper7.AlgebraPermissionWordExpression

/-! Numerical two-by-two, four-coordinate matrix multiplication on
the actual RAM. Each of the fixed 16 resulting coefficients is a
straight-line word calculation with all carries and products charged. -/
namespace Paper7.QuantumMatrixProgram
open QuantumCyclotomic QuantumSegments QuantumPolynomial PermissionWordExpression
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
abbrev Cell:=Bool×Bool×Bool×Fin 4
def term_ (a b:Fin 4→E Cell) (i j:Fin 4):E Cell:=.gate .mul (a i) (b j)
def product_ (a b:Fin 4→E Cell) (i:Fin 4):E Cell:=
  let t:=term_ a b
  ![E.gate .sub (.gate .sub (.gate .sub (t 0 0) (t 1 3)) (t 2 2)) (t 3 1),
    E.gate .sub (.gate .sub (.gate .add (t 0 1) (t 1 0)) (t 2 3)) (t 3 2),
    E.gate .sub (.gate .add (.gate .add (t 0 2) (t 1 1)) (t 2 0)) (t 3 3),
    E.gate .add (.gate .add (.gate .add (t 0 3) (t 1 2)) (t 2 1)) (t 3 0)] i
def coefficient (y x:Bool) (i:Fin 4):E Cell:=
  let productAt:=fun b=>product_ (fun j=>.input (false,y,b,j)) (fun j=>.input (true,b,x,j)) i
  .gate .add (productAt false) (productAt true)
def wordInput (A B:Matrix2 QuantumCyclotomic.Word) (q:Cell):ℤ:=
  coords ((if q.1 then B else A) q.2.1 q.2.2.1) q.2.2.2
theorem correct (A B:Matrix2 QuantumCyclotomic.Word) (w:ℕ) (y x:Bool) (i:Fin 4):
    (coefficient y x i).eval (fun j=>(wordInput A B j:FinitePrecision.Word w))=
      (coords (comp A B y x) i:FinitePrecision.Word w):=by
  fin_cases i <;>simp [coefficient,product_,term_,E.eval,Op.eval,wordInput,coords,comp,add,mul]
def stored {I:Type} (e:E I) (w:Term k) (key:I→Term k) (dst:Term k):Family k:=
  let B:=e.build w key (dst.plus w);.seq B.code (copyTemplate w B.address dst)
theorem stored_ {I:Type} (e:E I) (w:Term k) (key:I→Term k) (dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (x:I→FinitePrecision.Word (w.eval v)) (fit:∀i,(key i).eval v+w.eval v≤dst.eval v)
    (seed:∀i,view m ((key i).eval v) (w.eval v)=encode (w.eval v) (x i)):
    let out:=rows 0 m ((stored e w key dst).rows v)
    (∀i:ℕ,i<dst.eval v→ out i=m i) ∧ view out (dst.eval v) (w.eval v)=encode (w.eval v) (e.eval x):=by
  let B:=e.build w key (dst.plus w)
  let m1:=rows 0 m (B.code.rows v)
  have bound:=ordered e w key (dst.plus w) v
  have start:dst.eval v+w.eval v≤B.address.eval v:=bound.1
  have a:=computed e w key (dst.plus w) v m x (fun i=>(fit i).trans (Nat.le_add_right _ _)) seed
  simp only [stored,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi=>(copy_other _ _ _ _ m1 (.inl hi)).trans (a.1 i (hi.trans_le (Nat.le_add_right _ _))),
    (copy_value _ _ _ m1 (.inr start)).trans a.2⟩
theorem matrix_cell (A B:Matrix2 QuantumCyclotomic.Word) (w:Term k) (key:Cell→Term k) (dst:Term k) (v:Fin k→ℕ)
    (m:ℤ→Bool) (y x:Bool) (i:Fin 4) (fit:∀j,(key j).eval v+w.eval v≤dst.eval v)
    (seed:∀j,view m ((key j).eval v) (w.eval v)=encode (w.eval v) (wordInput A B j:FinitePrecision.Word (w.eval v))):
    let out:=rows 0 m ((stored (coefficient y x i) w key dst).rows v)
    (∀j:ℕ,j<dst.eval v→ out j=m j) ∧ view out (dst.eval v) (w.eval v)=encode (w.eval v) (coords (comp A B y x) i:FinitePrecision.Word (w.eval v)):=by
  obtain ⟨old,h⟩:=stored_ (coefficient y x i) w key dst v m _ fit seed
  exact ⟨old,h.trans (congrArg (encode _) (correct A B _ y x i))⟩
#print axioms matrix_cell
end Paper7.QuantumMatrixProgram
