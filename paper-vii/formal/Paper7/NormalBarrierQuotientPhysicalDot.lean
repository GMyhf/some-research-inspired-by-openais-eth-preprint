import Paper7.NormalBarrierQuotientShiftVector
import Paper7.NormalBarrierSparseResidualParity

/-! Two original short vector files are multiplied coordinatewise and the
actual bit gates fold parity.  Their returned bit is the F₂ dot product. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.PhysicalDot
open QuadraticVerifier RankReduction.Tape BinaryModulus.Physical NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators

def N : Term 1 := .var 0
def acc := N.plus N
def dst := acc.plus (.constant 1)
def pairBit : Rel 2 := .and (.read index) (.read (N.up.plus index))
def product := NativeGraphCounter.fill N dst dst pairBit
def code := Family.seq product (SparseResidual.accumulate N acc)
def vals (a b : X w) (j : ℕ) : F := if h:j<w then a ⟨j,h⟩*b ⟨j,h⟩ else 0

theorem parity (f : ℕ→F) (n : ℕ) : SparseResidual.foldBits (fun j=>bit (f j)) false n=bit (∑j∈Finset.range n,f j) := by
  induction n with
  | zero => simp [SparseResidual.foldBits,bit]
  | succ n ih => rw [SparseResidual.foldBits,ih,Finset.sum_range_succ,bit_add]

theorem sum (a b : X w) : (∑j∈Finset.range w,vals a b j)=dot a b := by
  rw [←Fin.sum_univ_eq_sum_range];unfold dot
  exact Finset.sum_congr rfl (fun i _=>dif_pos i.isLt)

theorem result (a b : X w) :
    let m := memory (ShiftVector.bytes a++ShiftVector.bytes b)
    let v := ShiftVector.vars w
    view (rows 0 m (code.rows v)) (acc.eval v) 1=[bit (dot a b)] := by
  let x := ShiftVector.bytes a
  let y := ShiftVector.bytes b
  let m := memory (x++y)
  let v := ShiftVector.vars w
  let prods := rows 0 m (product.rows v)
  let z := w+w
  have lx : x.length=w := ShiftVector.size a
  have ly : y.length=w := ShiftVector.size b
  have L (i : Fin w) : m i.val=bit (a i) := by
    change memory (x++y) i.val=_
    rw [prefix_memory _ _ _ (lx.symm ▸ i.isLt)]
    have core := memory_at x ⟨i.val,lx.symm ▸ i.isLt⟩
    simpa only [x,ShiftVector.bytes,List.get_eq_getElem,List.getElem_ofFn] using core
  have R (i : Fin w) : m (w+i.val:ℕ)=bit (b i) := by
    have offset := suffix_memory x y i.val
    rw [lx] at offset;change memory (x++y) (w+i.val:ℕ)=_;rw [offset]
    have core := memory_at y ⟨i.val,ly.symm ▸ i.isLt⟩
    simpa only [y,ShiftVector.bytes,List.get_eq_getElem,List.getElem_ofFn] using core
  have fill := NativeGraphCounter.filled N dst dst pairBit v m le_rfl
  have blank : prods z=false := by
    have keep := fill.1 z (by change z<z+1;omega)
    apply keep.trans
    exact memory_blank (x++y) z (Or.inr (by rw [List.length_append,lx,ly]))
  have bits (j : ℕ) (hj : j<w) : prods (z+1+j:ℕ)=bit (vals a b j) := by
    have get_ := fill.2 j hj
    have ni : N.up.eval (extend v j)=w := Term.lifted ..
    have ii : (index:Term 2).eval (extend v j)=j := index_value ..
    change prods (z+1+j:ℕ)=decide (pairBit.holds (extend v j) m (z+1)) at get_
    rw [get_]
    simp only [pairBit,Rel.holds,ii,Term.plus,Term.eval,Bin.eval,ni,show j<z+1 by dsimp [z];omega,
      show w+j<z+1 by dsimp [z];omega,true_and,vals,dif_pos hj,bit_mul]
    change decide (m (j:ℤ)=true ∧ m (w+j:ℕ)=true)=_
    rw [show m (j:ℤ)=_ from L ⟨j,hj⟩,show m (w+j:ℕ)=_ from R ⟨j,hj⟩]
    cases bit (a ⟨j,hj⟩) <;> cases bit (b ⟨j,hj⟩) <;>rfl
  have parity_ := (SparseResidual.accumulated N acc v prods (fun j=>bit (vals a b j)) bits).1
  change rows 0 prods _ z=SparseResidual.foldBits _ (prods z) w at parity_
  rw [blank,parity,sum] at parity_
  dsimp only
  rw [code,Family.rows,rows_append,view_ofFn,List.ofFn_succ,List.ofFn_zero]
  exact congrArg (fun b=>[b]) (by simpa only [Fin.val_zero,Nat.add_zero] using parity_)

theorem file {α : Type} {s : α→Word} {n : α→ℕ} {a b : (x : α)→X (n x)}
    (left : Prints s (fun x=>ShiftVector.bytes (a x))) (right : Prints s (fun x=>ShiftVector.bytes (b x))) :
    Prints s (fun x=>[bit (dot (a x) (b x))]) := by
  have len := left.length_.congr (fun x=>congrArg tally (ShiftVector.size (a x)))
  have framed := Files.frame s (by decide : 1≤252) (fun x=>ShiftVector.vars (n x)) _ (fun _=>len) (left.append right)
  obtain ⟨D,o,f,A,e,clock,record⟩ := PermissionExposedSliceFile.ordinary code (by decide : 1≤252) acc (.constant 1)
  apply framed.raw clock;intro x;exact (record _ _).trans (result ..)

end Paper7.NormalBarrier.QuotientRecovery.PhysicalDot

#print axioms Paper7.NormalBarrier.QuotientRecovery.PhysicalDot.file
