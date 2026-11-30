import Paper7.NativeRationalPairCanonical

namespace Paper7.NativeRational

instance (A m r:ℕ) (z:ℤ×ℕ):Decidable (Valid A m r z.1 z.2):=by
  unfold Valid
  infer_instance

def candidates (r m P:ℕ):List (ℤ×ℕ):=(List.range (2*(P+1)+1)).map (candidate r m)
def reconstruct (A m r P:ℕ):Option (ℤ×ℕ):=
  (candidates r m P).find? (fun z=>decide (Valid A m r z.1 z.2))

theorem reconstructed (A m r P:ℕ) (large:2*A^2<m) (mb:m≤2^P) (a:ℤ) (b:ℕ)
    (valid:Valid A m r a b):
    ∃z:ℤ×ℕ,reconstruct A m r P=some z ∧ Valid A m r z.1 z.2 ∧ (z.1:ℚ)/z.2=(a:ℚ)/b:=by
  obtain ⟨n,bound,good,_⟩:=candidate_exists A m r P large mb a b valid
  have member:candidate r m n∈candidates r m P:=by
    apply List.mem_map.mpr
    exact ⟨n,List.mem_range.mpr (by omega),rfl⟩
  have notnone:reconstruct A m r P≠none:=by
    intro no
    have bad:=List.find?_eq_none.mp no (candidate r m n) member
    exact bad (decide_eq_true good)
  obtain ⟨z,hz⟩:=Option.ne_none_iff_exists'.mp notnone
  have property:Valid A m r z.1 z.2:=by
    have h:=List.find?_some hz
    exact of_decide_eq_true h
  exact ⟨z,hz,property,unique A m r large z.1 a z.2 b property valid⟩

end Paper7.NativeRational
#print axioms Paper7.NativeRational.reconstructed
