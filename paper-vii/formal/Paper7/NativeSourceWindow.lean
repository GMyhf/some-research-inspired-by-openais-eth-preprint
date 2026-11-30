import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryMemory

/-! A subroutine receives its genuine finite source in a freshly
cleared, disjoint physical window. Previous work data need not be zero. -/
namespace Paper7.NativeSourceWindow
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem view_memory (m:ℤ→Bool) (a n j:ℕ) (hj:j<n):
    NativeBinary.memory (view m a n) j=m (a+j:ℕ):=by
  have read_:=memory_at (view m a n) ⟨j,by rw [view_length];exact hj⟩
  simpa only [view_ofFn,List.get_eq_getElem,List.getElem_ofFn] using read_

def prepareRows (span n a base:ℕ):List Row:=zeroRows span base++copyRows n a base

theorem old (span n a base:ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<base):
    rows 0 m (prepareRows span n a base) j=m j:=by
  rw [prepareRows,rows_append,copy_other n a base j _ (Or.inl hj)]
  exact map_old span _ _ base _ m j hj

theorem initialized (span a base:ℕ) (m:ℤ→Bool) (xs:List Bool)
    (fits:a+xs.length≤base) (raw:view m a xs.length=xs):
    ∀j:ℕ,j<span → rows 0 m (prepareRows span xs.length a base) (base+j:ℕ)=NativeBinary.memory xs j:=by
  let zero:=rows 0 m (zeroRows span base)
  let out:=rows 0 zero (copyRows xs.length a base)
  have zero_old (j:ℕ) (hj:j<base):zero j=m j:=map_old span _ _ base _ m j hj
  have source:view zero a xs.length=xs:=by
    apply Eq.trans ?_ raw
    apply view_congr
    intro i hi
    exact zero_old _ (by omega)
  have data_:view out base xs.length=xs:=
    (copy_value xs.length a base zero (Or.inl fits)).trans source
  have zeros:view zero base span=List.ofFn (fun _:Fin span=>false):=by
    rw [zero_value]
    simp only [low_digits,Nat.zero_testBit]
  have cells:=view_field zero base span (fun _:Fin span=>false) zeros
  intro j hj
  rw [prepareRows,rows_append]
  change out (base+j:ℕ)=_
  by_cases inside:j<xs.length
  · have actual:=view_memory out base xs.length j inside
    rw [data_] at actual
    exact actual.symm
  · have blank:=memory_blank xs (j:ℤ) (Or.inr (by omega))
    rw [blank]
    exact (copy_other xs.length a base (base+j) zero (Or.inr (by omega))).trans (cells ⟨j,hj⟩)

#print axioms initialized
end Paper7.NativeSourceWindow
