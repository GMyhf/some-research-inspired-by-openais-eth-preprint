import Paper7.NativeBinaryView
import Paper7.WordMultiTapeStreaming

/-! A finite supplied bit file is an actual blank-ended tape, not an
unbounded random-access value oracle. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape

def memory (xs : List Bool) : ℤ→Bool:=Streaming.sym false xs

theorem memory_at (xs : List Bool) (i : Fin xs.length) : memory xs i.val=xs.get i := by
  have nonnegative : ¬(i.val:ℤ)<0:=by omega
  simp only [memory,Streaming.sym,if_neg nonnegative,Int.toNat_natCast,
    List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]

theorem memory_view (xs : List Bool) : view (memory xs) 0 xs.length=xs := by
  rw [view_ofFn]
  have pointwise : (fun i : Fin xs.length=>memory xs (0+i.val:ℕ))=fun i=>xs.get i:=by
    funext i
    simpa only [Nat.zero_add] using memory_at xs i
  rw [pointwise,List.ofFn_get]

theorem memory_blank (xs : List Bool) (z : ℤ) (outside : z<0 ∨ xs.length≤z) : memory xs z=false := by
  rcases outside with low|high
  · simp only [memory,Streaming.sym,if_pos low]
  · have notlow : ¬z<0:=by omega
    have bound : xs.length≤z.toNat:=by omega
    simp only [memory,Streaming.sym,if_neg notlow,List.getElem?_eq_none bound,Option.getD_none]

#print axioms memory_view
end Paper7.NativeBinary
