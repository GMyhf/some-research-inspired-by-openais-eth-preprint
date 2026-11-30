import Paper7.NativeBinaryWords

/-! Exact slices of the physical Boolean memory, including concatenated
public records. There is no supplied random-access decoder. -/
namespace Paper7.NativeBinary

theorem view_length (m : ℤ→Bool) (a w : ℕ) : (view m a w).length=w := by
  rw [view_ofFn,List.length_ofFn]

theorem encode_length (x : FinitePrecision.Word w) : (encode w x).length=w := by
  simp [encode,BitStream.low_length]

theorem view_append (m : ℤ→Bool) (a n k : ℕ) :
    view m a (n+k)=view m a n++view m (a+n) k := by
  induction n generalizing a with
  | zero=>simp [view]
  | succ n ih=>
    rw [show n+1+k=(n+k)+1 by omega,view,view,List.cons_append,ih]
    rw [show a+1+n=a+(n+1) by omega]

theorem view_split (m : ℤ→Bool) (a : ℕ) (xs ys : List Bool)
    (h : view m a (xs++ys).length=xs++ys) :
    view m a xs.length=xs ∧ view m (a+xs.length) ys.length=ys := by
  rw [List.length_append,view_append] at h
  exact List.append_inj h (view_length m a xs.length)

theorem view_field (m : ℤ→Bool) (a n : ℕ) (f : Fin n→Bool)
    (h : view m a n=List.ofFn f) : ∀i : Fin n,m (a+i:ℕ)=f i := by
  rw [view_ofFn,List.ofFn_inj] at h
  exact congrFun h

#print axioms view_split
end Paper7.NativeBinary
