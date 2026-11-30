import Paper7.NormalBarrierRestrictions

/-! The source's actual zero-first search. Every branch invokes the
finite common-ball test; semantics compares the returned complete point
to every accepting superset of its zero set. -/

namespace Paper7.NormalBarrier
open scoped BigOperators

variable {V R:Type*} [DecidableEq V] [Fintype V] [AddCommGroup R] [DecidableEq R]

noncomputable def greedy (t:ℕ) (f:Finset V→R) : List V→Finset V→Finset V→Finset V
  | [],Z,_ => Z
  | i::xs,Z,O => if test t f (insert i Z) O then greedy t f xs (insert i Z) O else greedy t f xs Z (insert i O)

structure Winner (f:Finset V→R) (Z O E:Finset V) : Prop where
  zero : Z⊆E
  one : Disjoint E O
  accepts : f E≠0
  maximal : ∀U,E⊆U→Disjoint U O→f U≠0→U=E

theorem greedy_correct (T:Finset (Finset V)) (c:Finset V→R) (t:ℕ) (cap:T.card≤t)
    (xs:List V) (Z O:Finset V) (nd:xs.Nodup) (cover:∀i:V,i∈Z∨i∈O∨i∈xs) (free:∀i∈xs,i∉Z ∧ i∉O)
    (dis:Disjoint Z O) (ok:possible (moment T c) Z O) : Winner (moment T c) Z O (greedy t (moment T c) xs Z O) := by
  induction xs generalizing Z O with
  | nil =>
    have forces (E:Finset V) (d:Disjoint E O) : E⊆Z := by
      intro i hi
      rcases cover i with a|b|h
      · exact a
      · exact (Finset.disjoint_left.mp d hi b).elim
      · simp at h
    obtain ⟨E,sub,d,nz⟩ := ok
    have eq := Finset.Subset.antisymm sub (forces E d)
    exact ⟨Finset.Subset.rfl,dis,eq ▸ nz,fun U below uo _ => Finset.Subset.antisymm (forces U uo) below⟩
  | cons i xs ih =>
    let f := moment T c
    obtain ⟨notmem,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨iz,io⟩ := free i List.mem_cons_self
    have dis' : Disjoint (insert i Z) O := Finset.disjoint_insert_left.mpr ⟨io,dis⟩
    have leftCover (j:V) : j∈insert i Z∨j∈O∨j∈xs := by
      rcases cover j with z|o|a
      · exact Or.inl (Finset.mem_insert_of_mem z)
      · exact Or.inr (Or.inl o)
      · rcases List.mem_cons.mp a with rfl|tail
        · exact Or.inl (Finset.mem_insert_self ..)
        · exact Or.inr (Or.inr tail)
    have rightCover (j:V) : j∈Z∨j∈insert i O∨j∈xs := by
      rcases cover j with z|o|a
      · exact Or.inl z
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem o))
      · rcases List.mem_cons.mp a with rfl|tail
        · exact Or.inr (Or.inl (Finset.mem_insert_self ..))
        · exact Or.inr (Or.inr tail)
    have fresh (j) (h:j∈xs) : j≠i ∧ j∉Z ∧ j∉O := ⟨fun eq => notmem (eq ▸ h),free j (List.mem_cons_of_mem _ h)⟩
    rw [greedy]
    split
    next yes =>
      have l := ih (insert i Z) O nd' leftCover (fun j h => by obtain ⟨a,b,c'⟩ := fresh j h; simp [a,b,c'])
        dis' ((test_correct T c t cap _ _ dis').mp yes)
      exact ⟨(Finset.subset_insert ..).trans l.zero,l.one,l.accepts,l.maximal⟩
    next no =>
      have never := (test_correct T c t cap _ _ dis').not.mp no
      have right : possible f Z (insert i O) := by
        obtain ⟨E,eq,d,nz⟩ := ok
        have missed : i∉E := fun he => never ⟨E,Finset.insert_subset he eq,d,nz⟩
        exact ⟨E,eq,Finset.disjoint_insert_right.mpr ⟨missed,d⟩,nz⟩
      have r := ih Z (insert i O) nd' rightCover (fun j h => by obtain ⟨a,b,c'⟩ := fresh j h; simp [a,b,c'])
        (Finset.disjoint_insert_right.mpr ⟨iz,dis⟩) right
      refine ⟨r.zero,(Finset.disjoint_insert_right.mp r.one).2,r.accepts,?_⟩
      intro U up uo u
      have missed : i∉U := fun he => never ⟨U,Finset.insert_subset he (r.zero.trans up),uo,u⟩
      exact r.maximal U up (Finset.disjoint_insert_right.mpr ⟨missed,uo⟩) u

noncomputable def select (t:ℕ) (f:Finset V→R) : Finset V := greedy t f (Finset.univ:Finset V).toList ∅ ∅

theorem select_correct (T:Finset (Finset V)) (c:Finset V→R) (t:ℕ) (cap:T.card≤t)
    (nonzero:∃x,moment T c x≠0) : Winner (moment T c) ∅ ∅ (select t (moment T c)) := by
  obtain ⟨x,hit⟩ := nonzero
  exact greedy_correct T c t cap _ _ _ (Finset.nodup_toList _) (by simp) (by simp) (by simp)
    ⟨x,Finset.empty_subset _,by simp,hit⟩

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.greedy_correct
#print axioms Paper7.NormalBarrier.select_correct
