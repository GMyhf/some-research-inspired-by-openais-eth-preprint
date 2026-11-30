import Paper7.NativeRationalReconstruction

namespace Paper7.NativeRational

def Fits (A:ℕ) (z:ℤ×ℕ):Prop:=z.1.natAbs≤A ∧ z.2≤A
instance (A:ℕ) (z:ℤ×ℕ):Decidable (Fits A z):=inferInstanceAs (Decidable (_∧_))

def select (A:ℕ) (z:ℕ→ℤ×ℕ):ℕ→ℤ×ℕ
  | 0=>(0,1)
  | n+1=>if Fits A (z n) then z n else select A z n

theorem candidate_fits (A r m n:ℕ):Fits A (candidate r m n) ↔
    Valid A m r (candidate r m n).1 (candidate r m n).2:=by
  constructor
  · intro good
    refine ⟨good.1,pair_positive r m n,good.2,?_⟩
    change (m:ℤ)∣(r:ℤ)*(convPair r m n).2-
      ((r:ℤ)*(convPair r m n).2-(m:ℤ)*(convPair r m n).1)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  · intro good;exact ⟨good.1,good.2.2.1⟩

theorem selection_dichotomy (A:ℕ) (z:ℕ→ℤ×ℕ) (N:ℕ):
    (∃i<N,select A z N=z i ∧ Fits A (z i)) ∨ ∀i<N,¬Fits A (z i):=by
  induction N with
  | zero=>exact Or.inr (by intro i hi;omega)
  | succ N ih=>
    by_cases yes:Fits A (z N)
    · exact Or.inl ⟨N,by omega,by rw [select,if_pos yes],yes⟩
    · rw [select,if_neg yes]
      rcases ih with ⟨i,hi,eq_,good⟩|none
      · exact Or.inl ⟨i,by omega,eq_,good⟩
      · right
        intro i hi
        by_cases last_:i=N
        · simpa only [last_] using yes
        · exact none i (by omega)

theorem selected (A m r P:ℕ) (large:2*A^2<m) (mb:m≤2^P) (a:ℤ) (b:ℕ)
    (valid:Valid A m r a b):
    let z:=select A (candidate r m) (2*(P+1)+1)
    Valid A m r z.1 z.2 ∧ (z.1:ℚ)/z.2=(a:ℚ)/b:=by
  obtain ⟨n,nb,good,_⟩:=candidate_exists A m r P large mb a b valid
  have yes:= (candidate_fits A r m n).mpr good
  rcases selection_dichotomy A (candidate r m) (2*(P+1)+1) with ⟨i,_,eq_,fit⟩|none
  · dsimp only
    rw [eq_]
    have result:=(candidate_fits A r m i).mp fit
    exact ⟨result,unique A m r large _ a _ b result valid⟩
  · exact False.elim (none n (by omega) yes)

end Paper7.NativeRational
#print axioms Paper7.NativeRational.selected
