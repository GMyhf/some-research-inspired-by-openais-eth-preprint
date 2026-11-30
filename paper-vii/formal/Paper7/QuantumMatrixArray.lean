import Paper7.QuantumMatrixWordProgram

/-! The 16 output words of a matrix product are physically placed
consecutively. The original two operand arrays are preserved throughout,
including after any number of previously written output words. -/
namespace Paper7.QuantumMatrixProgram
open QuantumCyclotomic QuantumSegments QuantumPolynomial PermissionWordExpression
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
def yAt (j:ℕ):Bool:=j/8%2=1
def xAt (j:ℕ):Bool:=j/4%2=1
def cAt (j:ℕ):Fin 4:=⟨j%4,Nat.mod_lt _ (by decide)⟩
def off (d w:Term k) (j:ℕ):Term k:=d.plus ((Term.constant j).times w)
def array (w:Term k) (key:Cell→Term k) (d:Term k):ℕ→Family k
  | 0=>.empty
  | j+1=>.seq (array w key d j) (stored (coefficient (yAt j) (xAt j) (cAt j)) w key (off d w j))
def blockValue (A B:Matrix2 QuantumCyclotomic.Word) (w j:ℕ):=encode w (coords (comp A B (yAt j) (xAt j)) (cAt j):FinitePrecision.Word w)
theorem array_ (A B:Matrix2 QuantumCyclotomic.Word) (w:Term k) (key:Cell→Term k) (d:Term k) (v:Fin k→ℕ)
    (m:ℤ→Bool) (fit:∀i,(key i).eval v+w.eval v≤d.eval v)
    (seed:∀i,view m ((key i).eval v) (w.eval v)=encode (w.eval v) (wordInput A B i:FinitePrecision.Word (w.eval v))) (n:ℕ):
    let o:=rows 0 m ((array w key d n).rows v)
    (∀i:ℕ,i<d.eval v→ o i=m i) ∧ ∀j<n,view o ((off d w j).eval v) (w.eval v)=blockValue A B (w.eval v) j:=by
  induction n with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ n ih=>
    let m1:=rows 0 m ((array w key d n).rows v)
    have lo:d.eval v≤(off d w n).eval v:=Nat.le_add_right _ _
    have a:=matrix_cell A B w key (off d w n) v m1 (yAt n) (xAt n) (cAt n)
      (fun i=>(fit i).trans lo) (fun i=>(below_view m m1 _ _ _ ih.1 (fit i)).trans (seed i))
    simp only [array,Family.rows,rows_append]
    refine ⟨fun i hi=>(a.1 i (hi.trans_le lo)).trans (ih.1 i hi),?_⟩
    intro j hj;by_cases eq:j=n
    · subst j;exact a.2
    · have lt:j<n:=by omega
      have lim:((off d w j).eval v)+w.eval v≤(off d w n).eval v:=by
        simp only [off,Term.plus,Term.eval,Bin.eval,Term.times_value]
        have ord:=Nat.mul_le_mul_right (w.eval v) lt;rw [Nat.succ_mul] at ord;omega
      exact (below_view m1 _ _ _ _ a.1 lim).trans (ih.2 j lt)
def position (y x:Bool) (i:Fin 4):=8*y.toNat+4*x.toNat+i.val
theorem matrix_array (A B:Matrix2 QuantumCyclotomic.Word) (w:Term k) (key:Cell→Term k) (d:Term k) (v:Fin k→ℕ)
    (m:ℤ→Bool) (fit:∀i,(key i).eval v+w.eval v≤d.eval v)
    (seed:∀i,view m ((key i).eval v) (w.eval v)=encode (w.eval v) (wordInput A B i:FinitePrecision.Word (w.eval v))) (y x:Bool) (i:Fin 4):
    let out:=rows 0 m ((array w key d 16).rows v)
    view out ((off d w (position y x i)).eval v) (w.eval v)=encode (w.eval v) (coords (comp A B y x) i:FinitePrecision.Word (w.eval v)):=by
  have bound_:position y x i<16:=by cases y <;>cases x <;>fin_cases i <;>decide
  have one:=(array_ A B w key d v m fit seed 16).2 (position y x i) bound_
  have py:yAt (position y x i)=y:=by cases y <;>cases x <;>fin_cases i <;>decide
  have px:xAt (position y x i)=x:=by cases y <;>cases x <;>fin_cases i <;>decide
  have pc:cAt (position y x i)=i:=by cases y <;>cases x <;>fin_cases i <;>decide
  simpa only [blockValue,py,px,pc] using one
#print axioms matrix_array
end Paper7.QuantumMatrixProgram
