import Paper7.MainGreedyHashRound

/-! Completeness of the ordered candidate list and the size of every
intermediate system, including the discarded candidates. -/
namespace Paper7.MainGreedy

theorem option_mem {m:ℕ} (ec:Fin m×Bool):ec∈options (List.finRange m):=by
  rcases ec with ⟨e,c⟩;apply List.mem_flatMap.mpr;refine ⟨e,List.mem_finRange _,?_⟩;cases c <;>simp

theorem full {m p:ℕ} (r:Row m):r∈rows m p↔r.length=p:=by
  refine ⟨row_length,?_⟩
  induction r generalizing p with
  | nil=>rintro rfl;simp [rows]
  | cons e r ih=>rintro rfl;exact List.mem_flatMap.mpr ⟨e,option_mem e,List.mem_map.mpr ⟨r,(ih rfl),rfl⟩⟩

theorem option_distinct (m:ℕ):(options (List.finRange m)).Nodup:=by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _=>by simp, (List.nodup_finRange m).imp ?_⟩
  intro a b ne x ha hb
  simp at ha hb
  rcases ha with rfl|rfl <;>rcases hb with h|h <;>exact ne (congrArg Prod.fst h)

theorem distinct (m p:ℕ):(rows m p).Nodup:=by
  induction p with
  | zero=>simp [rows]
  | succ p ih=>
    apply List.nodup_flatMap.mpr
    refine ⟨fun ec _=>ih.map (fun _ _ h=>List.cons.inj h |>.2),(option_distinct m).imp ?_⟩
    intro a b ne l ha hb
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨y,_,same⟩:=List.mem_map.mp hb
    exact ne (List.cons.inj same).1.symm

theorem structure_ {α:Type} {m p:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (j:ℕ) (pos:0<m):
    (freeze as v p A j).length=A.length+j ∧ ∀r∈freeze as v p A j,r∈A ∨ r.length=p:=by
  induction j with
  | zero=>exact ⟨rfl,fun _ hr=>Or.inl hr⟩
  | succ j ih=>
    refine ⟨by change (freeze as v p A j).length+1=_;rw [ih.1,Nat.add_assoc],?_⟩
    intro r hr;rcases List.mem_cons.mp hr with rfl|hr
    · exact Or.inr (row_length (selected (p:=p) _ pos).1)
    · exact ih.2 _ hr

theorem candidate_size {α:Type} {m n p d:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (j:ℕ) (pos:0<m)
    (stage:j<3*n) (initialCount:A.length≤3*n) (initialWidth:∀r∈A,r.length≤d) (r:Row m) (candidate:r∈rows m p):
    (r::freeze as v p A j).length≤6*n ∧ ∀q∈r::freeze as v p A j,q.length≤max d p:=by
  have hh:=structure_ (p:=p) as v A j pos
  refine ⟨by simp only [List.length_cons,hh.1];omega,?_⟩
  intro q h;rcases List.mem_cons.mp h with rfl|h
  · rw [row_length candidate];exact le_max_right ..
  · rcases hh.2 _ h with initial_|len
    · exact (initialWidth _ initial_).trans (le_max_left ..)
    · rw [len];exact le_max_right ..

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.distinct
#print axioms Paper7.MainGreedy.candidate_size
