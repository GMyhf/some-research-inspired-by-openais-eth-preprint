import SharpFlowerReverseLane

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure ReverseBitmap (k : ℕ) where
  slots : ℕ
  bitmap : Word
  exact : bitmap.length=(slots+1)^k

namespace ReverseBitmap
variable {k : ℕ}
theorem positive (x : ReverseBitmap k) : 0<x.bitmap.length := by rw [x.exact]; positivity

def acc (x : ReverseBitmap k) : ℕ→List (Finset (Fin x.slots))
  | 0=>[]
  | j+1=> if h:j<x.bitmap.length then
    if x.bitmap[j] then x.acc j++[heart k ⟨j,x.slots⟩] else x.acc j
    else x.acc j

def state (x : ReverseBitmap k) (j : ℕ) : Word :=
  pair (pair (tally j) (tally x.slots)) (pair (x.bitmap.drop j) (records (x.acc j)))

def tick (x : ReverseBitmap k) (j : ℕ) (h:j<x.bitmap.length) : ReverseLane k :=
  ⟨⟨j,x.slots⟩,x.exact ▸ h,x.bitmap[j],x.bitmap.drop (j+1),x.acc j⟩

theorem event (x : ReverseBitmap k) (j : ℕ) (h:j<x.bitmap.length) :
    (x.tick j h).input=false::x.state j ∧
    (x.tick j h).output=decide (x.bitmap.length ≤ j+1)::x.state (j+1) := by
  have done_ : (x.bitmap.drop (j+1)).isEmpty=decide (x.bitmap.length ≤ j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  constructor
  · unfold tick ReverseLane.input state
    rw [List.drop_eq_getElem_cons h]
    rfl
  · unfold tick ReverseLane.output state
    rw [done_]
    simp only [acc,dif_pos h]

theorem collected (x : ReverseBitmap k) (j : ℕ) (hj : j≤x.bitmap.length)
    (C : Finset (Fin x.slots)) :
    C∈x.acc j ↔ ∃ (i : ℕ) (h:i<x.bitmap.length),
      i<j ∧ x.bitmap[i]=true ∧ heart k ⟨i,x.slots⟩=C := by
  induction j with
  | zero=>simp [acc]
  | succ j ih =>
    have h : j<x.bitmap.length := by omega
    have old := ih (by omega)
    simp only [acc,dif_pos h]
    by_cases lane : x.bitmap[j]=true
    · rw [if_pos lane,List.mem_append,List.mem_singleton,old]
      constructor
      · rintro (⟨i,hi,ord,b,e⟩ | e)
        · exact ⟨i,hi,by omega,b,e⟩
        · exact ⟨j,h,by omega,lane,e.symm⟩
      · rintro ⟨i,hi,ord,b,e⟩
        by_cases eq:i=j
        · subst i
          exact Or.inr e.symm
        · exact Or.inl ⟨i,hi,by omega,b,e⟩
    · rw [if_neg lane,old]
      constructor
      · rintro ⟨i,hi,ord,b,e⟩
        exact ⟨i,hi,by omega,b,e⟩
      · rintro ⟨i,hi,ord,b,e⟩
        have ne : i≠j := by
          intro same
          subst i
          exact lane b
        exact ⟨i,hi,by omega,b,e⟩

end ReverseBitmap

/-- Complete ordinary reverse traversal, with one measured tick for
every bitmap bit, including false lanes. Produces one raw row for
each true lane, preserving the exact image before deduplication. -/
theorem actual_reverse_raw (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ x : ReverseBitmap k,
      let T := fun j=>A*((false::x.state j).length+1)^a
      let F := K*((x.state 0).length+(x.state x.bitmap.length).length+1)^e
      ∃ t≤F+spent x.state T x.bitmap.length,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state x.bitmap.length)) t
          (max F (spaceAt x.state T x.bitmap.length)) := by
  classical
  obtain ⟨D,d,A,a,step_⟩ := (ReverseLane.actual_step k).returns
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  refine ⟨Z,o,A,a,K,e,?_⟩
  intro x
  let n:=x.bitmap.length
  let T j:=A*((false::x.state j).length+1)^a
  have one (j : ℕ) (h:j<n) : ∃ t≤T j,
      FileCall.Returns D d (Fields.word (false::x.state j))
        (Fields.word (decide (n≤j+1)::x.state (j+1))) t (T j) := by
    obtain ⟨t,ht,ret⟩ := step_ (x.tick j h)
    rw [(x.event j h).1] at ht ret
    rw [(x.event j h).2] at ret
    exact ⟨t,ht,space_mono ret ht⟩
  let time j:=if h:j<n then (one j h).choose else 0
  have hrun : Runs D d n x.state time T (fun j=>decide (n≤j)) := by
    refine ⟨by simp [n,x.positive.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [time,dif_pos h] using (one j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ n x.state time T _ hrun
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  simpa only [time,dif_pos h] using (one j h).choose_spec.1

#print axioms actual_reverse_raw
end ETHSharpOuter.SparseDfs.Flower

