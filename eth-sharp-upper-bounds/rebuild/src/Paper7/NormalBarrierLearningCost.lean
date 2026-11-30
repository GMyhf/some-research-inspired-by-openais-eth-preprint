import Paper7.NormalBarrierLearning

/-! An instrumented entry-oracle execution for sparse learning. Each
short-circuiting probe of a residual uses one original table entry.
Recovered scalar coefficients are stored, so subsequent corrections
can be applied from the saved list. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V R:Type*} [DecidableEq V] [Fintype V] [AddCommGroup R] [DecidableEq R]

def anyScan {I:Type*} (p:I→Bool) : List I→Bool×ℕ
  | [] => (false,0)
  | a::as => if p a then (true,1) else let r := anyScan p as; (r.1,1+r.2)

theorem anyScan_ok {I:Type*} (p:I→Bool) (l:List I) : (anyScan p l).1=l.any p ∧ (anyScan p l).2≤l.length := by
  induction l with
  | nil => simp [anyScan]
  | cons i ls ih =>
    cases h:p i <;> simp [anyScan,h,ih.1]
    omega

noncomputable def testRun (t:ℕ) (f:Finset V→R) (Z O:Finset V) := anyScan (fun D => decide (f (pinned Z O D)≠0))
  (informationSet V (min (Fintype.card V) (Nat.log 2 t))).toList

noncomputable def ballCost (V:Type*) [Fintype V] (t:ℕ) := volume (Fintype.card V) (min (Fintype.card V) (Nat.log 2 t))

theorem testRun_ok (t:ℕ) (f:Finset V→R) (Z O:Finset V) :
    (testRun t f Z O).1=test t f Z O ∧ (testRun t f Z O).2≤ballCost V t := by
  simpa only [testRun,test,Finset.length_toList,card_informationSet,ballCost] using
    anyScan_ok (fun D => decide (f (pinned Z O D)≠0)) (informationSet V (min (Fintype.card V) (Nat.log 2 t))).toList

noncomputable def greedyRun (t:ℕ) (f:Finset V→R) : List V→Finset V→Finset V→Finset V×ℕ
  | [],Z,_ => (Z,0)
  | i::xs,Z,O =>
    let branch := testRun t f (insert i Z) O
    let rest := if branch.1 then greedyRun t f xs (insert i Z) O else greedyRun t f xs Z (insert i O)
    (rest.1,branch.2+rest.2)

theorem greedyRun_ok (t:ℕ) (f:Finset V→R) (xs:List V) (Z O:Finset V) :
    (greedyRun t f xs Z O).1=greedy t f xs Z O ∧ (greedyRun t f xs Z O).2≤xs.length*ballCost V t := by
  induction xs generalizing Z O with
  | nil => simp [greedyRun,greedy]
  | cons i xs ih =>
    obtain ⟨eq,cap⟩ := testRun_ok t f (insert i Z) O
    simp only [greedyRun,greedy,eq,List.length_cons,Nat.succ_mul]
    split
    · obtain ⟨a,b⟩ := ih (insert i Z) O; exact ⟨a,by omega⟩
    · obtain ⟨a,b⟩ := ih Z (insert i O); exact ⟨a,by omega⟩

noncomputable def recoverRun (t:ℕ) : ℕ→(Finset V→R)→List (Finset V×R)×ℕ
  | 0,_ => ([],0)
  | n+1,f =>
    let check := testRun t f ∅ ∅
    if check.1 then
      let a := greedyRun t f (Finset.univ:Finset V).toList ∅ ∅
      let value := f a.1
      let rest := recoverRun t n (remove f a.1ᶜ value)
      ((a.1ᶜ,value)::rest.1,check.2+a.2+1+rest.2)
    else ([],check.2)

theorem recoverRun_ok (t fuel:ℕ) (f:Finset V→R) :
    (recoverRun t fuel f).1=recover t fuel f ∧ (recoverRun t fuel f).2≤fuel*((Fintype.card V+1)*ballCost V t+1) := by
  induction fuel generalizing f with
  | zero => simp [recoverRun,recover]
  | succ n ih =>
    obtain ⟨check,cap⟩ := testRun_ok t f ∅ ∅
    obtain ⟨pick,pbound⟩ := greedyRun_ok t f (Finset.univ:Finset V).toList ∅ ∅
    simp only [Finset.length_toList,Finset.card_univ] at pbound
    simp only [recoverRun,recover,check,pick]
    split
    · let E := select t f
      obtain ⟨val,h⟩ := ih (remove f Eᶜ (f E))
      change (Eᶜ,f E)::(recoverRun t n (remove f Eᶜ (f E))).1=(Eᶜ,f E)::recover t n (remove f Eᶜ (f E)) ∧ _
      refine ⟨by rw [val],?_⟩
      change (testRun t f ∅ ∅).2+(greedyRun t f (Finset.univ:Finset V).toList ∅ ∅).2+1+
        (recoverRun t n (remove f Eᶜ (f E))).2≤_
      rw [Nat.succ_mul,Nat.succ_mul]
      rw [Nat.succ_mul] at h
      omega
    · refine ⟨rfl,?_⟩
      rw [Nat.succ_mul,Nat.succ_mul]; omega

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.recoverRun_ok
