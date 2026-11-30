import Paper7.NativeCyclicProduct
import Paper7.NativeBinaryMux
import Paper7.NativeBinarySubview

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem selected (w r a b flag d:ℕ) {n:ℕ} (m:ℤ→Bool) (x y:Cyclic n r)
    (af:a+w*r≤d) (bf:b+w*r≤d) (ff:flag<d)
    (ax:Rep w r m a x) (by_:Rep w r m b y):
    let out:=rows 0 m (muxRows (w*r) a b flag d)
    (∀i:ℕ,i<d → out i=m i) ∧ Rep w r out (d+2*(w*r)) (if m flag then x else y):=by
  let out:=rows 0 m (muxRows (w*r) a b flag d)
  have all_:=mux_value (w*r) a b flag d m af bf ff
  have fits (i:ℕ) (hi:i<r):w*i+w≤w*r:=by
    have h:=Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at h
    exact h
  refine ⟨mux_old _ _ _ _ _ _,?_⟩
  cases bit:m flag
  · simp only [bit,Bool.false_eq_true,if_false] at all_ ⊢
    intro i hi
    exact (subview out m (d+2*(w*r)) b (w*r) all_ (w*i) w (fits i hi)).trans (by_ i hi)
  · simp only [bit,if_true] at all_ ⊢
    intro i hi
    exact (subview out m (d+2*(w*r)) a (w*r) all_ (w*i) w (fits i hi)).trans (ax i hi)

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.selected
