import Paper7.DenseGridPortNames

/-! The original planar nearest-neighbor square and its two actual
parity classes. Every numerical table belongs to the same vertex as
the geometric price, with between one and four incident table ports. -/
namespace Paper7.DenseGridPrice.Checkerboard
open Grid BalancedFactors ProductContraction

def black {n : ℕ} (v : Vertex n) := (v.1.val+v.2.val)%2=0
instance {n} (v : Vertex n) : Decidable (black v) := inferInstanceAs (Decidable ((v.1.val+v.2.val)%2=0))
abbrev Left (n : ℕ) := {v : Vertex n // black v}
abbrev Right (n : ℕ) := {v : Vertex n // ¬black v}

theorem alternates {n : ℕ} (e : Edge n) : black (target e) ↔ ¬black (source e) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · change (i.val+(j.val+1))%2=0 ↔ ¬(i.val+j.val)%2=0;omega
  · change (i.val+1+j.val)%2=0 ↔ ¬(i.val+j.val)%2=0;omega

def side {n : ℕ} (e : Edge n) := decide (¬black (source e))
theorem left_color {n : ℕ} (e : Edge n) : black (Square.ends e (side e)) := by
  by_cases h : black (source e)
  · simpa only [side,decide_eq_false_iff_not.mpr (not_not_intro h),Square.ends,Bool.false_eq_true,if_false] using h
  · simpa only [side,decide_eq_true_eq.mpr h,Square.ends,if_true] using (alternates e).mpr h
theorem right_color {n : ℕ} (e : Edge n) : ¬black (Square.ends e (!side e)) := by
  by_cases h : black (source e)
  · have no := (mt (alternates e).mp (not_not_intro h))
    simpa only [side,decide_eq_false_iff_not.mpr (not_not_intro h),Bool.not_false,Square.ends,if_true] using no
  · simpa only [side,decide_eq_true_eq.mpr h,Bool.not_true,Square.ends,Bool.false_eq_true,if_false] using h

def graph (n : ℕ) : Coloring (@Square.ends n) (Left n) (Right n) where
  vertices := Equiv.sumCompl black
  left := fun e => ⟨Square.ends e (side e),left_color e⟩
  right := fun e => ⟨Square.ends e (!side e),right_color e⟩
  side := side
  atLeft _ := rfl
  atRight _ := rfl

theorem incident {n : ℕ} (hn : 0<n) (v : Vertex n) : ∃ e b, Square.ends e b=v := by
  rcases v with ⟨i,j⟩
  cases j using Fin.cases with
  | zero => exact ⟨Sum.inl (i,⟨0,hn⟩),false,rfl⟩
  | succ j => exact ⟨Sum.inl (i,j),true,rfl⟩

theorem left_live {n : ℕ} (hn : 0<n) (v : Left n) : Nonempty (Ports (graph n).left v) := by
  obtain ⟨e,b,h⟩ := incident hn v.val
  exact ⟨⟨e,((graph n).left_end (v:=v) h).2⟩⟩

theorem right_live {n : ℕ} (hn : 0<n) (v : Right n) : Nonempty (Ports (graph n).right v) := by
  obtain ⟨e,b,h⟩ := incident hn v.val
  exact ⟨⟨e,((graph n).right_end (v:=v) h).2⟩⟩

def vertical {n : ℕ} : Edge n → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem directed_unique {n : ℕ} {i j : Edge n} {b : Bool}
    (h : vertical i=vertical j) (eq_ : Square.ends i b=Square.ends j b) : i=j := by
  rcases i with ⟨v,t⟩|⟨v,t⟩ <;> rcases j with ⟨u,r⟩|⟨u,r⟩ <;> cases b <;>
    simp_all [vertical,Square.ends,source,target]

theorem left_degree {n : ℕ} (v : Left n) : Fintype.card (Ports (graph n).left v) ≤ 4 := by
  let tag := fun i : Ports (graph n).left v => (vertical i.val,side i.val)
  have inj : Function.Injective tag := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ ht
    have htag : (vertical i,side i)=(vertical j,side j) := ht
    have end_ := congrArg Subtype.val (hi.trans hj.symm)
    change Square.ends i (side i) = Square.ends j (side j) at end_
    rw [← (show side i=side j from congrArg Prod.snd htag)] at end_
    exact Subtype.ext (directed_unique (congrArg Prod.fst htag) end_)
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective _ inj

theorem right_degree {n : ℕ} (v : Right n) : Fintype.card (Ports (graph n).right v) ≤ 4 := by
  let tag := fun i : Ports (graph n).right v => (vertical i.val,!side i.val)
  have inj : Function.Injective tag := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ ht
    have htag : (vertical i,!side i)=(vertical j,!side j) := ht
    have end_ := congrArg Subtype.val (hi.trans hj.symm)
    change Square.ends i (!side i) = Square.ends j (!side j) at end_
    rw [← (show (!side i)=(!side j) from congrArg Prod.snd htag)] at end_
    exact Subtype.ext (directed_unique (congrArg Prod.fst htag) end_)
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective _ inj

theorem sides (n : ℕ) : Fintype.card (Left n)+Fintype.card (Right n) = (n+1)^2 := by
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pow_two] using Fintype.card_congr (graph n).vertices

theorem lift_size (n q : ℕ) (positive : 0 < q) :
    liftWork (graph n).left (Fin q) + liftWork (graph n).right (Fin q) ≤ (n+1)^2*(q^4+1) := by
  have bound {A : Type} [Fintype A] [DecidableEq A] (f : Edge n → A) (deg : ∀v,Fintype.card (Ports f v)≤4) :
      liftWork f (Fin q) ≤ Fintype.card A*(q^4+1) := by
    unfold liftWork
    calc (∑ v,(Fintype.card (Ports f v → Fin q)+1)) ≤ ∑ _ : A,(q^4+1) := by
           apply Finset.sum_le_sum;intro i _
           simp only [Fintype.card_fun,Fintype.card_fin]
           exact Nat.add_le_add_right (Nat.pow_le_pow_right positive (deg i)) _
         _ = _ := by simp
  have h := Nat.add_le_add (bound _ left_degree) (bound _ right_degree)
  rwa [← Nat.add_mul,sides] at h

end Paper7.DenseGridPrice.Checkerboard
#print axioms Paper7.DenseGridPrice.Checkerboard.left_degree
#print axioms Paper7.DenseGridPrice.Checkerboard.lift_size
