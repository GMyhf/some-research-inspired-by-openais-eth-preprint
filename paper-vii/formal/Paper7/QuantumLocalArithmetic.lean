import Paper7.QuantumMatrixArray
import Paper7.QuantumDoubledWords

/-! The local ket word, bra conjugate and the unmeasured quiet-line
sum of two squared norms are computed by fixed ordinary word
arithmetic. In the latter case both input column entries participate. -/
namespace Paper7.QuantumLocalArithmetic
open QuantumCyclotomic QuantumPolynomial QuantumDoubled PermissionWordExpression QuantumMatrixProgram
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
abbrev Key:=Bool×Fin 4
inductive Mode | ket | bra | quiet | product deriving DecidableEq
def outcome:Mode→Word→Word→Word
  | .ket,a,_=>a | .bra,a,_=>conj a | .quiet,a,b=>add (squared a) (squared b) | .product,a,b=>mul a b
def arg (a b:Word) (j:Key):ℤ:=coords (if j.1 then b else a) j.2
def leaf (b:Bool) (i:Fin 4):E Key:=.input (b,i)
def neg (e:E Key):E Key:=.gate .sub (.gate .sub e e) e
def A (s:Bool):E Key:=let f:=leaf s;let sq:=fun i=>E.gate .mul (f i) (f i)
  .gate .add (.gate .add (.gate .add (sq 0) (sq 1)) (sq 2)) (sq 3)
def B (s:Bool):E Key:=let f:=leaf s;let p:=fun i j=>E.gate .mul (f i) (f j)
  .gate .add (.gate .add (.gate .sub (p 0 1) (p 0 3)) (p 1 2)) (p 2 3)
def collapse:E Cell→E Key
  | .input j=>.input (j.1,j.2.2.2)
  | .gate op a b=>.gate op (collapse a) (collapse b)
def formula (kind:Mode) (i:Fin 4):E Key:=match kind with
  | .product=>collapse (product_ (fun j=>.input (false,false,false,j)) (fun j=>.input (true,false,false,j)) i)
  | .ket=>leaf false i
  | .bra=>![leaf false 0,neg (leaf false 3),neg (leaf false 2),neg (leaf false 1)] i
  | .quiet=>
    let bothA:=E.gate .add (A false) (A true);let bothB:=E.gate .add (B false) (B true)
    ![bothA,bothB,E.gate .sub (leaf false 0) (leaf false 0),neg bothB] i
theorem correct (c:Mode) (u v:Word) (w:ℕ) (i:Fin 4):
    (formula c i).eval (fun k=>(arg u v k:FinitePrecision.Word w))=(coords (outcome c u v) i:FinitePrecision.Word w):=by
  cases c <;>fin_cases i <;>simp [formula,collapse,product_,term_,leaf,neg,A,B,E.eval,Op.eval,arg,coords,outcome,conj,squared,add,mul] <;>ring
def program (c:Mode) (w:Term k) (key:Key→Term k) (dst:Term k):ℕ→Family k
  | 0=>.empty
  | j+1=>.seq (program c w key dst j) (stored (formula c (cAt j)) w key (off dst w j))
theorem run_ (c:Mode) (a b:Word) (w:Term k) (key:Key→Term k) (dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fit:∀i,(key i).eval v+w.eval v≤dst.eval v)
    (seed:∀i,view m ((key i).eval v) (w.eval v)=encode (w.eval v) (arg a b i:FinitePrecision.Word (w.eval v))) (n:ℕ):
    let q:=rows 0 m ((program c w key dst n).rows v)
    agree (dst.eval v) q m ∧ ∀j<n,view q ((off dst w j).eval v) (w.eval v)=encode (w.eval v) (coords (outcome c a b) (cAt j):FinitePrecision.Word (w.eval v)):=by
  induction n with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ n ih=>
    let prev:=rows 0 m ((program c w key dst n).rows v);let d:=off dst w n
    have low:dst.eval v≤d.eval v:=Nat.le_add_right .. 
    have h:=stored_ (formula c (cAt n)) w key d v prev (fun i=>(arg a b i:FinitePrecision.Word (w.eval v)))
      (fun i=>(fit i).trans low) (fun i=>(below_view m prev _ _ _ ih.1 (fit i)).trans (seed i))
    simp only [program,Family.rows,rows_append]
    refine ⟨fun j hj=>(h.1 j (hj.trans_le low)).trans (ih.1 j hj),?_⟩
    intro j hj;by_cases eq:j=n
    · subst j;exact h.2.trans (congrArg (encode _) (correct c a b _ _))
    · have earlier:j<n:=by omega
      have cap:(off dst w j).eval v+w.eval v≤d.eval v:=by
        simp only [d,off,Term.plus,Term.times_value,Term.eval,Bin.eval]
        have order:=Nat.mul_le_mul_right (w.eval v) earlier;rw [Nat.succ_mul] at order;omega
      exact (below_view prev _ _ _ _ h.1 cap).trans (ih.2 j earlier)
#print axioms correct
#print axioms run_
end Paper7.QuantumLocalArithmetic
