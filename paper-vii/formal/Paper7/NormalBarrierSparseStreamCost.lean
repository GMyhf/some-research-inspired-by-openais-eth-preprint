import Paper7.NormalBarrierSparseRecognition
import Mathlib.Data.List.Nodup

/-! The actual depth-first learner, including its non-promised runs,
uses the original small-ball bound. It never constructs the full cube. -/

namespace Paper7.NormalBarrier.SparseRecognition
open CapacityPatternsFinite
variable {V : Type*} [DecidableEq V]

theorem small_nodup (ids : List V) (k : ℕ) (nd : ids.Nodup) : (small ids k).Nodup := by
  induction ids generalizing k with
  | nil=>simp [small]
  | cons i ids ih=>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    have absent (k : ℕ) (A : Finset V) (hA : A∈small ids k) : i∉A:=
      fun hi=>fresh (List.mem_toFinset.mp (((small_mem ids k tail A).mp hA).1 hi))
    cases k with
    | zero=>simp [small]
    | succ k=>
      apply List.Nodup.append (ih _ tail)
      · apply (ih _ tail).map_on
        intro A hA B hB eq
        have er:=congrArg (fun S : Finset V=>S.erase i) eq
        simpa [absent _ A hA,absent _ B hB] using er
      · intro A hA hB
        obtain ⟨B,_,rfl⟩:=List.mem_map.mp hB
        exact absent _ _ hA (Finset.mem_insert_self ..)

theorem small_length (w k : ℕ) : (small (List.finRange w) k).length=volume w k := by
  have eq:(small (List.finRange w) k).toFinset=informationSet (Fin w) k:=by
    ext A
    simp only [List.mem_toFinset,small_mem _ _ (List.nodup_finRange w),mem_informationSet]
    simp
  rw [←List.toFinset_card_of_nodup (small_nodup _ _ (List.nodup_finRange w)),eq,card_informationSet,Fintype.card_fin]

variable {w : ℕ}

def testRun (t : ℕ) (f : Support w→F) (Z O : Support w) : Scan :=
  scan (fun D=>decide (f (pinned Z O D)≠0)) (List.finRange w)
    (min w (Nat.log 2 t)) ∅

def balls (w t : ℕ) := volume w (min w (Nat.log 2 t))

theorem balls_polynomial (w t : ℕ) : balls w t≤(w+1)^(Nat.log 2 t) := by
  have small:=small_bound (List.finRange w) (min w (Nat.log 2 t))
  rw [small_length,List.length_finRange] at small
  exact small.trans (Nat.pow_le_pow_right (by omega) (min_le_right ..))

theorem testRun_value (t : ℕ) (f : Support w→F) (Z O : Support w) :
    (testRun t f Z O).hit=test t f Z O := rfl

theorem testRun_queries (t : ℕ) (f : Support w→F) (Z O : Support w) :
    (testRun t f Z O).queries≤balls w t := by
  simpa only [testRun,balls,small_length] using scan_queries
    (fun D=>decide (f (pinned Z O D)≠0)) (List.finRange w) (min w (Nat.log 2 t)) ∅

theorem testRun_calls (t : ℕ) (f : Support w→F) (Z O : Support w) :
    (testRun t f Z O).calls≤(w+1)*balls w t := by
  simpa only [testRun,balls,small_length,List.length_finRange] using scan_calls
    (fun D=>decide (f (pinned Z O D)≠0)) (List.finRange w) (min w (Nat.log 2 t)) ∅

theorem testRun_peak (t : ℕ) (f : Support w→F) (Z O : Support w) :
    (testRun t f Z O).peak≤w+1 := by
  simpa only [testRun,List.length_finRange] using scan_peak
    (fun D=>decide (f (pinned Z O D)≠0)) (List.finRange w) (min w (Nat.log 2 t)) ∅

def greedyRun (t : ℕ) (f : Support w→F) : List (Fin w)→Support w→Support w→Support w×ℕ
  | [],Z,_ => (Z,0)
  | i::ids,Z,O=>
    let check:=testRun t f (insert i Z) O
    let rest:=if check.hit then greedyRun t f ids (insert i Z) O else greedyRun t f ids Z (insert i O)
    (rest.1,check.queries+rest.2)

theorem greedyRun_ok (t : ℕ) (f : Support w→F) (ids : List (Fin w)) (Z O : Support w) :
    (greedyRun t f ids Z O).1=greedy t f ids Z O ∧
    (greedyRun t f ids Z O).2 ≤ ids.length*balls w t := by
  induction ids generalizing Z O with
  | nil=>simp [greedyRun,greedy]
  | cons i ids ih=>
    have cap:=testRun_queries t f (insert i Z) O
    simp only [greedyRun,greedy,testRun_value,List.length_cons,Nat.succ_mul]
    split
    · obtain ⟨a,b⟩:=ih (insert i Z) O;exact ⟨a,by omega⟩
    · obtain ⟨a,b⟩:=ih Z (insert i O);exact ⟨a,by omega⟩

def recoverRun (t : ℕ) : ℕ→(Support w→F)→List (Support w×F)×ℕ
  | 0,_=>([],0)
  | fuel+1,f=>
    let check:=testRun t f ∅ ∅
    if check.hit then
      let pick:=greedyRun t f (List.finRange w) ∅ ∅
      let value:=f pick.1
      let rest:=recoverRun t fuel (remove f pick.1ᶜ value)
      ((pick.1ᶜ,value)::rest.1,check.queries+pick.2+1+rest.2)
    else ([],check.queries)

theorem recoverRun_ok (t fuel : ℕ) (f : Support w→F) :
    (recoverRun t fuel f).1=recover t fuel f ∧
    (recoverRun t fuel f).2≤fuel*((w+1)*balls w t+1) := by
  induction fuel generalizing f with
  | zero=>simp [recoverRun,recover]
  | succ fuel ih=>
    have cap:=testRun_queries t f ∅ ∅
    obtain ⟨pick,pbound⟩:=greedyRun_ok t f (List.finRange w) ∅ ∅
    simp only [List.length_finRange] at pbound
    simp only [recoverRun,recover,testRun_value,pick]
    split
    · let E:=select t f
      obtain ⟨val,bound⟩:=ih (remove f Eᶜ (f E))
      change (Eᶜ,f E)::(recoverRun t fuel (remove f Eᶜ (f E))).1=
        (Eᶜ,f E)::recover t fuel (remove f Eᶜ (f E)) ∧ _
      refine ⟨by rw [val],?_⟩
      change (testRun t f ∅ ∅).queries+(greedyRun t f (List.finRange w) ∅ ∅).2+1+
        (recoverRun t fuel (remove f Eᶜ (f E))).2≤_
      rw [Nat.succ_mul,Nat.succ_mul]
      rw [Nat.succ_mul] at bound
      omega
    · refine ⟨rfl,?_⟩
      rw [Nat.succ_mul,Nat.succ_mul];omega

#print axioms small_length
#print axioms testRun_calls
#print axioms testRun_peak
#print axioms recoverRun_ok
end Paper7.NormalBarrier.SparseRecognition
