import Paper7.DNNFNiceTable

namespace Paper7.DNNF

variable {V : Type} [DecidableEq V] {N w : ℕ}

def Nice.value (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool) (a : Addr N w) :=
  (T.table hw).dag.sem x ((T.table hw).code a)

theorem Nice.value_eq (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool) (a : Addr N w) :
    T.value hw x a ↔ (T.cell hw a).sem x (T.value hw x) := (T.table hw).sem_at x a

theorem Nice.pass_false (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool) {i : Fin N}
    (k : Fin (2^w)) {j : Fin i.val} (h : T.step i=.pass j) :
    ¬T.value hw x (entry i k .low) := by
  rw [T.value_eq]
  simp [cell,entry,h,Gate.sem]

theorem Nice.forget_left (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool) {i : Fin N}
    (k : Fin (2^w)) {j : Fin i.val} {v : V} (h : T.step i=.forget v j) :
    T.value hw x (entry i k .left) ↔ x v=false ∧ T.value hw x (T.childAddr hw i k j false) := by
  rw [T.value_eq hw x (entry i k .left)]
  simp only [cell,entry,h,sem_and_pair]
  rw [T.value_eq hw x ((i,k),.low)]
  simp [cell,h,Gate.sem]

theorem Nice.forget_right (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool) {i : Fin N}
    (k : Fin (2^w)) {j : Fin i.val} {v : V} (h : T.step i=.forget v j) :
    T.value hw x (entry i k .right) ↔ x v=true ∧ T.value hw x (T.childAddr hw i k j true) := by
  rw [T.value_eq hw x (entry i k .right)]
  simp only [cell,entry,h,sem_and_pair]
  rw [T.value_eq hw x ((i,k),.high)]
  simp [cell,h,Gate.sem]

theorem Nice.table_deterministic (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) :
    (T.table hw).dag.Deterministic := by
  apply GateTable.deterministic
  rintro ⟨⟨i,k⟩,p⟩ f he x hx
  change T.cell hw _=.branch false f at he
  change T.value hw x (f false) ∧ T.value hw x (f true) at hx
  cases h : T.step i <;> by_cases allowed : T.decode hw i k∈T.rows i <;>
    cases p <;> simp [cell,h,allowed] at he
  all_goals subst f
  · exact T.pass_false hw x k h hx.1
  · have hl := ((T.forget_left hw x k h).mp hx.1).1
    have hr := ((T.forget_right hw x k h).mp hx.2).1
    simp_all

def Nice.stepValue (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool)
    (i : Fin N) (k : Fin (2^w)) : BagStep V (Fin i.val) → Prop
  | .leaf => True
  | .pass j => T.value hw x (T.childAddr hw i k j false)
  | .forget v j => T.value hw x (T.childAddr hw i k j (x v))
  | .join j z => T.value hw x (T.childAddr hw i k j false) ∧ T.value hw x (T.childAddr hw i k z false)

theorem Nice.result_value (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (x : V→Bool)
    (i : Fin N) (k : Fin (2^w)) : T.value hw x (entry i k .result) ↔
    T.decode hw i k∈T.rows i ∧ T.stepValue hw x i k (T.step i) := by
  rw [T.value_eq]
  by_cases allowed : T.decode hw i k∈T.rows i
  · simp only [cell,entry,allowed,if_true,true_and]
    cases h : T.step i with
    | leaf => simp [Gate.sem,stepValue]
    | join j z => exact sem_and_pair _ _ _ _
    | pass j =>
      rw [sem_or_pair]
      exact or_iff_right (T.pass_false hw x k h)
    | forget v j =>
      rw [sem_or_pair]
      change T.value hw x (entry i k .left) ∨ T.value hw x (entry i k .right) ↔ _
      rw [T.forget_left hw x k h,T.forget_right hw x k h]
      cases he : x v <;> simp [stepValue,he]
  · simp [cell,entry,allowed,Gate.sem]

theorem Nice.actual_correct (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (valid : T.Valid)
    (x : V→Bool) (i : Fin N) :
    T.value hw x (entry i (T.rowCode hw i (T.boundary i x)) .result) ↔ T.actual x i := by
  rw [T.result_value,Nice.actual.eq_1 T x i,T.decode_code]
  apply and_congr_right
  intro _
  have hv := valid i
  cases h : T.step i with
  | leaf => rfl
  | pass j =>
    simp only [h] at hv
    simp only [stepValue,BagStep.accept,childAddr,T.decode_code,T.child_pass hv x]
    exact T.actual_correct hw valid x (down i j)
  | forget v j =>
    simp only [h] at hv
    simp only [stepValue,BagStep.accept,childAddr,T.decode_code,T.child_forget hv.1 x]
    exact T.actual_correct hw valid x (down i j)
  | join j z =>
    simp only [h] at hv
    simp only [stepValue,BagStep.accept,childAddr,T.decode_code,T.child_pass hv.1 x,T.child_pass hv.2.1 x]
    exact and_congr (T.actual_correct hw valid x (down i j)) (T.actual_correct hw valid x (down i z))
termination_by i.val
decreasing_by all_goals first | exact j.isLt | exact z.isLt

end Paper7.DNNF

#print axioms Paper7.DNNF.Nice.table_deterministic
#print axioms Paper7.DNNF.Nice.actual_correct
