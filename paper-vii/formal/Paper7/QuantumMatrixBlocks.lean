import Paper7.QuantumGateCatalogue

/-! Actual contiguous four-coordinate matrix banks support physical
copying and genuine cyclotomic matrix multiplication with every input
cell protected. Both operate on the same low-order two's-complement
words that the chronological gate literals generate. -/
namespace Paper7.QuantumMatrixBlocks
open QuantumGates QuantumCyclotomic QuantumSegments QuantumPolynomial QuantumMatrixProgram
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def Holds (w a:ℕ) (m:ℤ→Bool) (A:Matrix2 Word):Prop:=∀y x i,
  view m (a+position y x i*w) w=encode w (coords (A y x) i:FinitePrecision.Word w)
theorem in_block (w:ℕ) (y x:Bool) (i:Fin 4):position y x i*w+w≤16*w:=by
  have b:position y x i+1≤16:=by cases y <;>cases x <;>fin_cases i <;>decide
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w b
theorem below (w a d:ℕ) (m q:ℤ→Bool) (A:Matrix2 Word) (h:Holds w a m A) (f:agree d q m) (lim:a+16*w≤d):Holds w a q A:=by
  intro y x i;refine (below_view m q d _ _ f ?_).trans (h y x i);have hi:=in_block w y x i;omega
def width_ (w:Term k):=(Term.constant 16).times w
def move (w a d:Term k):=copyTemplate (width_ w) a d
theorem moved (w a d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (A:Matrix2 Word)
    (ok:a.eval v+16*w.eval v≤d.eval v) (h:Holds (w.eval v) (a.eval v) m A):
    let q:=rows 0 m ((move w a d).rows v)
    agree (d.eval v) q m ∧ Holds (w.eval v) (d.eval v) q A:=by
  let W:=w.eval v;let D:=d.eval v;let B:=a.eval v;let q:=rows 0 m (copyRows (16*W) B D)
  have whole:view q D (16*W)=List.ofFn (fun j:Fin (16*W)=>m (B+j.val:ℕ)):=(copy_value _ _ _ _ (Or.inl ok)).trans (view_ofFn ..)
  simp only [move,copy_template,width_,Term.times_value,Term.eval];refine ⟨fun j hj=>copy_other _ _ _ _ _ (Or.inl hj),?_⟩
  intro y x i;refine Eq.trans ?_ (h y x i)
  rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext j
  have hi:=in_block W y x i
  have z:=view_field q D (16*W) _ whole ⟨position y x i*W+j.val,by have h:=j.isLt;change j.val<W at h;omega⟩
  simpa only [Nat.add_assoc] using z
def locations (w a b:Term k) (j:Cell):Term k:=off (if j.1 then b else a) w (position j.2.1 j.2.2.1 j.2.2.2)
def prod (w a b d:Term k):Family k:=array w (locations w a b) d 16
theorem multiplied (w a b d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (A B:Matrix2 Word)
    (ar:a.eval v+16*w.eval v≤d.eval v) (br:b.eval v+16*w.eval v≤d.eval v)
    (ha:Holds (w.eval v) (a.eval v) m A) (hb:Holds (w.eval v) (b.eval v) m B):
    let q:=rows 0 m ((prod w a b d).rows v)
    agree (d.eval v) q m ∧ Holds (w.eval v) (d.eval v) q (comp A B):=by
  let key:=locations w a b
  have at_ (h:Term k) (j:ℕ):(off h w j).eval v=h.eval v+j*w.eval v:=by simp only [off,Term.plus,Term.times_value,Term.eval,Bin.eval]
  have fit (j:Cell):(key j).eval v+w.eval v≤d.eval v:=by
    obtain ⟨s,y,x,i⟩:=j;have cap:=in_block (w.eval v) y x i
    cases s with
    | false=>change (off a w (position y x i)).eval v+w.eval v≤d.eval v;rw [at_];omega
    | true=>change (off b w (position y x i)).eval v+w.eval v≤d.eval v;rw [at_];omega
  have ready (j:Cell):view m ((key j).eval v) (w.eval v)=encode (w.eval v) (wordInput A B j:FinitePrecision.Word (w.eval v)):=by
    obtain ⟨s,y,x,i⟩:=j;cases s with
    | false=>change view m ((off a w _).eval v) _=_;rw [at_];exact ha y x i
    | true=>change view m ((off b w _).eval v) _=_;rw [at_];exact hb y x i
  refine ⟨(array_ A B w key d v m fit ready 16).1,?_⟩;intro y x i
  rw [←at_];exact matrix_array A B w key d v m fit ready y x i
#print axioms multiplied
end Paper7.QuantumMatrixBlocks
