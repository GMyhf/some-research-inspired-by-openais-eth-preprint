import Paper7.NativeBinaryView

/-! Equality of complete real memory windows implies equality of each
contained coordinate word at its original address. -/
namespace Paper7.NativeBinary

theorem subview (m b : ℤ→Bool) (a d N : ℕ) (same:view m a N=view b d N)
    (u w : ℕ) (bound:u+w≤N):view m (a+u) w=view b (d+u) w:=by
  simp only [view_ofFn,List.ofFn_inj] at same ⊢
  funext i
  have h:=congrFun same ⟨u+i.val,by have:=i.isLt;omega⟩
  simpa only [Nat.add_assoc] using h

#print axioms subview
end Paper7.NativeBinary
