import Paper7.AlgebraPermissionExposedModelCount
import Paper7.AlgebraPermissionExposedSourceFlags
import Paper7.AlgebraPermissionExposedShiftRun
import Paper7.RawFamilyRAMViews

/-! Keep the returned trimmed count in front of the unmodified original
ordered signed clause file. A relocated input scan preserves this word and its
actual empty/unused flags feed the shift table on the same memory. -/
namespace Paper7.PermissionExposedOriginalCount
open DefinitionalCNF PermissionIndexedFile PermissionExposedCountShift PermissionExposedUsed
  PermissionExposedSourceFlags NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages ReductionLanguages
open scoped Matrix Classical
attribute [local instance] Classical.propDecidable

def W:Term 4:=X.plus (.constant 1)
def params:Fin 4→Term 4:=Term.var
def scan:Family 4:=Family.Window.place PermissionExposedSourceFlags.family params W
def emptyT:Term 4:=W.plus limit
def flagsT:Term 4:=W.plus flags
def dstT:Term 4:=flagsT.plus X
def program:Family 4:=.seq scan (PermissionExposedShiftRun.emit X W (.constant 0) flagsT emptyT dstT)
def payload {n:ℕ} (F:CNF (Fin n)) (x:ℕ):List Bool:=BitStream.low (n+1) x []++write F
def dim {n:ℕ} (F:CNF (Fin n)):Fin 4→ℕ:=![width n F.length,F.length,(write F).length,n]
def addr {n:ℕ} (F:CNF (Fin n)):=dstT.eval (dim F)+n*(n+1)

theorem appended (xs ys:List Bool) (i:ℕ):memory (xs++ys) (xs.length+i:ℕ)=memory ys i:=by
  by_cases in_:i<ys.length
  · have ix:xs.length+i<(xs++ys).length:=by rw [List.length_append];omega
    have h:=memory_at (xs++ys) ⟨xs.length+i,ix⟩
    have y:=memory_at ys ⟨i,in_⟩
    rw [h,y];simp only [List.get_eq_getElem,List.getElem_append_right (by omega:xs.length≤xs.length+i),Nat.add_sub_cancel_left]
  · rw [memory_blank _ _ (Or.inr (by rw [List.length_append];omega)),memory_blank _ _ (Or.inr (by omega))]


theorem result_ {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (x:ℕ):
    view (rows 0 (memory (payload F x)) (program.rows (dim F))) (addr F) (n+1)=
      BitStream.low (n+1) (value x (decide ([]∈F)) (unused F) n) []:=by
  let v:=dim F;let xs:=BitStream.low (n+1) x [];let m:=memory (payload F x);let raw:=memory (write F)
  have width_:xs.length=n+1:=by rw [show xs=BitStream.low (n+1) x [] from rfl,low_digits,List.length_ofFn]
  have xv:X.eval v=n:=rfl;have wv:W.eval v=n+1:=rfl
  have pp:Family.Window.args params v=v:=rfl
  have corr:=Family.Window.run_exact PermissionExposedSourceFlags.family params W v m raw (by
    intro i;change memory (xs++write F) (W.eval v+i:ℕ)=raw i
    rw [wv,←width_];exact appended xs (write F) i)
  rw [pp] at corr
  let M':=rows 0 m (scan.rows v)
  have known:=PermissionExposedSourceFlags.computed F three v ⟨rfl,rfl,rfl,rfl⟩
  have bad:M' (emptyT.eval v)=decide ([]∈F):=(corr.1 _).trans known.1
  have flags_ (i:ℕ) (hi:i<n):M' (flagsT.eval v+i:ℕ)=unused F i:=by
    change M' (W.eval v+flags.eval v+i:ℕ)=_
    rw [Nat.add_assoc];exact (corr.1 _).trans (known.2.1 i hi)
  have word:view m 0 (n+1)=xs:=by
    have pre:=PermissionExposedInputFile.at_slice [] xs (write F)
    rw [List.length_nil,List.nil_append,width_] at pre;exact pre
  have source_ (j:ℕ) (hj:j<W.eval v):M' (0+j:ℕ)=x.testBit j:=by
    rw [Nat.zero_add]
    have bit: m (0+j:ℕ)=x.testBit j:=(low_at ..).mp word ⟨j,hj⟩
    rw [Nat.zero_add] at bit;exact (corr.2 j hj).trans bit
  have eval_:=PermissionExposedShiftRun.computed X W (.constant 0) flagsT emptyT dstT v M' x (decide ([]∈F)) (unused F)
    (by change 0+W.eval v≤W.eval v+flags.eval v+X.eval v;omega) (by rfl)
    (by change W.eval v+limit.eval v<W.eval v+(limit.eval v+1)+X.eval v;omega) source_ bad flags_
  simpa only [program,Family.rows,rows_append] using eval_.2

theorem exact_count {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3):
    view (rows 0 (memory (payload F (PermissionExposedModelCount.core F))) (program.rows (dim F))) (addr F) (n+1)=
      BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  rw [result_ F three,PermissionExposedModelCount.resized]

#print axioms exact_count
end Paper7.PermissionExposedOriginalCount
