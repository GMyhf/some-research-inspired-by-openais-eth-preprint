import Paper7.NativeDfsBankMachine

/-! An issued address is read while every ancestor row is still alive.
The root is row zero. The current top can be removed without changing
any earlier cursor, including when the current mode digit is zero. -/
namespace Paper7.NativeDfsBudget.Bank

theorem beneath {q:ℕ} {ws:List ℕ} {ss:List Slot} {s:Slot} (h:Fits q ws (s::ss)):Fits q ws ss:=
  ⟨h.1,h.2.1,(Nat.le_succ _).trans h.2.2.1,fun t ht=>h.2.2.2 t (List.mem_cons_of_mem _ ht)⟩

theorem field_bounds (q i:ℕ) (f:Fin 3) {v:ℕ} (hv:v<q):
    q≤field q i f.val v ∧ field q i f.val v<start q (i+1):=by
  have b:q≤base q:=Nat.le_add_right ..
  fin_cases f <;>simp only [field,start,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.zero_mul,Nat.one_mul] <;>omega

theorem old_row {q v i:ℕ} {ws:List ℕ} {ss:List Slot} {s:Slot} (ok:Fits q ws (s::ss)) (f:Fin 3) (hv:v<q) (past:i<ss.length):
    image q ws (s::ss) (field q i f.val v)↔image q ws ss (field q i f.val v):=by
  obtain ⟨low,high⟩:=field_bounds q i f hv
  have end_:=high.trans_le (start_mono q past)
  have read_:=retained (a:=field q i f.val v) ok
  have sz:ss.length<q:=by have a:=ok.1;have b:=ok.2.2.1;simp only [List.length_cons] at b;omega
  change _↔_ ∨ _ ∨ _
  rw [or_iff_right (by omega:field q i f.val v≠ss.length)]
  exact ⟨fun h=>read_.mp ⟨low,end_,h⟩,fun h=>(read_.mpr h).2.2⟩

theorem frame_value {q v i:ℕ} {ws:List ℕ} {ss:List Slot} {s:Slot} (ok:Fits q ws ss) (f:Fin 3)
    (hv:v<q) (ht:ss.reverse[i]?=some s):
    image q ws ss (field q i f.val v)↔v=(![s.budget,s.degree,s.cursor]:Fin 3→ℕ) f:=by
  induction ss with
  | nil=>simp at ht
  | cons t ts ih=>
    have len:i<ts.length+1:=by
      have h: i<(t::ts).reverse.length:=(List.getElem?_eq_some_iff.mp ht).choose
      simpa using h
    rw [List.reverse_cons] at ht
    by_cases below:i<ts.length
    · rw [List.getElem?_append_left (by simpa only [List.length_reverse] using below)] at ht
      exact (old_row ok f hv below).trans (ih (beneath ok) ht)
    · have last:i=ts.length:=by omega
      have same:t=s:=by
        rw [List.getElem?_append_right (by simpa only [List.length_reverse] using (Nat.le_of_not_gt below)),List.length_reverse,last,Nat.sub_self] at ht
        exact Option.some.inj ht
      subst t;exact top ok hv f last

theorem issue_digit {q i:ℕ} {ws:List ℕ} {ss:List Slot} {s:Slot} (ok:Fits q ws (s::ss)) (done_:ss.length=ws.length)
    (j:Fin ss.length) {ram:ℤ→Bool} (rep:Hardware.Represents q ws (s::ss) ram) (hi:i<q):
    let a:=(ss.reverse[j.val]'(by simp))
    (ram (field q j.val 2 i)=true ↔ i=a.cursor) ∧
    (issue ws (s::ss)).head?=some ((ss.reverse).map (fun b=>b.cursor-1)):=by
  let a:=ss.reverse[j.val]'(by simp)
  have ht:ss.reverse[j.val]?=some a:=List.getElem?_eq_getElem (by simp)
  have both:=field_bounds q j.val (2:Fin 3) hi
  have jf:j.val+1≤q:=by have h:=ok.1;have jj:=j.isLt;omega
  have fits:=both.2.trans_le (start_mono q jf)
  have below_:j.val<ss.length:=j.isLt
  refine ⟨(rep _ fits).trans ((old_row ok (2:Fin 3) hi below_).trans (frame_value (beneath ok) (2:Fin 3) hi ht)),?_⟩
  simp only [issue,done_,lt_self_iff_false,if_false,List.head?_cons,digits,List.map_reverse]
end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.issue_digit
