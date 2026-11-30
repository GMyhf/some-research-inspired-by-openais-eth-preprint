import Paper7.NativeArithmeticThresholdClock

/-! Exact multiplicity for the actual single-clock physical verifier.
The extra threshold choices count canonical word representatives;
coincident weights and signed residues are never identified as paths. -/
namespace Paper7.NativeArithmeticFile.Threshold
open FinitePrecision Finset
open scoped BigOperators

noncomputable def acceptingCount (w n : ℕ) (ps : List (Instruction w)) (t : ℕ) : ℕ:=
  Nat.card {u:(Fin n→Bool)×(Fin w→Bool) // accept w n ps t u.1 u.2=true}

theorem exact_count (w n : ℕ) (ps : List (Instruction w)) (t : ℕ) (f : (Fin n→Bool)→Word w)
    (correct : ∀x y,accept w n ps t x y=decide (FiniteThreshold.number y<(f x).val)) :
    acceptingCount w n ps t=∑x,(f x).val := by
  classical
  let C (x : Fin n→Bool):={y:Fin w→Bool // FiniteThreshold.number y<(f x).val}
  let e : {u:(Fin n→Bool)×(Fin w→Bool) // accept w n ps t u.1 u.2=true} ≃ ((x:Fin n→Bool)×C x):={
    toFun u:=⟨u.val.1,⟨u.val.2,by have h:=u.property;rw [correct] at h;exact of_decide_eq_true h⟩⟩
    invFun u:=⟨(u.1,u.2.val),by rw [correct];exact decide_eq_true u.2.property⟩
    left_inv _:=rfl
    right_inv _:=rfl }
  rw [acceptingCount,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply sum_congr rfl
  intro x hx
  exact (Nat.card_eq_fintype_card.symm.trans (FiniteThreshold.threshold_count w (f x).val (ZMod.val_lt _).le))

theorem residue_count (w n : ℕ) (ps : List (Instruction w)) (t : ℕ) (f : (Fin n→Bool)→Word w)
    (correct : ∀x y,accept w n ps t x y=decide (FiniteThreshold.number y<(f x).val)) :
    (acceptingCount w n ps t:Word w)=∑x,f x := by
  rw [exact_count w n ps t f correct,Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  exact ZMod.natCast_zmod_val _

theorem weighted_uniform :
    ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),n+w≤N → ps.length≤N →
      Valid (NativeBoolean.Evaluation.base (n+w)) ps →
      ∀f : (Fin n→Bool)→Word w,(∀x y,value w n ps x y=f x) →
      acceptingCount w n ps (C*(N+1)^e)=∑x,(f x).val ∧
      (acceptingCount w n ps (C*(N+1)^e):Word w)=∑x,f x := by
  obtain ⟨C,e,clock⟩:=clocked
  refine ⟨C,e,?_⟩
  intro w n ps N hn hg valid f meaning
  have correct (x : Fin n→Bool) (y : Fin w→Bool) :
      accept w n ps (C*(N+1)^e) x y=decide (FiniteThreshold.number y<(f x).val):=by
    rw [clock w n ps N hn hg valid x y,meaning x y]
  exact ⟨exact_count w n ps _ f correct,residue_count w n ps _ f correct⟩

#print axioms weighted_uniform
end Paper7.NativeArithmeticFile.Threshold
