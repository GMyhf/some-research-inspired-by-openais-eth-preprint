import Paper7.NativeBinaryPrefixMemory

/-! The unary header has a unique delimiter in the real finite tape,
independently of the following bytes. -/
namespace Paper7.NativeUnaryHeader
open NativeBinary
def headed (m:ℤ→Bool) (b:ℕ):Prop:=(∀j:ℕ,j<b→m j=true) ∧ m b=false
theorem at_nat (xs:List Bool) (i:ℕ):memory xs i=xs[i]?.getD false:=by
  simp [memory,WordSimulation.MultiTape.Streaming.sym]

theorem unique_ (b B:ℕ) (tail:List Bool):
    headed (memory (List.replicate B true++false::tail)) b ↔ b=B:=by
  let m:=memory (List.replicate B true++false::tail)
  have h:headed m B:=by
    constructor
    · intro j hj;dsimp only [m]
      rw [prefix_memory _ _ _ (by simpa using hj),at_nat,List.getElem?_eq_getElem (by simpa using hj)];simp
    · simp [m,at_nat]
  constructor
  · intro hh
    rcases lt_trichotomy b B with lt|eq|gt
    · exact False.elim (Bool.noConfusion ((h.1 _ lt).symm.trans hh.2))
    · exact eq
    · exact False.elim (Bool.noConfusion ((hh.1 _ gt).symm.trans h.2))
  · rintro rfl;exact h

end Paper7.NativeUnaryHeader
#print axioms Paper7.NativeUnaryHeader.unique_
