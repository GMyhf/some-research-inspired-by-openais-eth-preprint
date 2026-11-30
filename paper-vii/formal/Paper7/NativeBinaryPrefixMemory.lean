import Paper7.NativeBinaryMemory

/-! Prefixing actual finite bits shifts each following data cell and
preserves the genuine trailing blank region. -/
namespace Paper7.NativeBinary

theorem suffix_memory (xs ys : List Bool) (j : ℕ):
    memory (xs++ys) (xs.length+j:ℕ)=memory ys j:=by
  have a : ¬((xs.length+j:ℕ):ℤ)<0:=by omega
  have b : ¬(j:ℤ)<0:=by omega
  simp only [memory,WordSimulation.MultiTape.Streaming.sym,if_neg a,if_neg b,Int.toNat_natCast]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem prefix_memory (xs ys : List Bool) (j : ℕ) (inside:j<xs.length):
    memory (xs++ys) j=memory xs j:=by
  have a : ¬(j:ℤ)<0:=by omega
  simp only [memory,WordSimulation.MultiTape.Streaming.sym,if_neg a,Int.toNat_natCast]
  rw [List.getElem?_append_left inside]

theorem suffix_view (xs ys : List Bool) (a w : ℕ):
    view (memory (xs++ys)) (xs.length+a) w=view (memory ys) a w:=by
  simp only [view_ofFn,List.ofFn_inj]
  funext i
  rw [Nat.add_assoc,suffix_memory]

#print axioms suffix_view
end Paper7.NativeBinary
