import Paper7.HamiltonianFamily

/-! Deterministic bounded reachability tests the actual Hamiltonian edge
predicate. The scan has no guessed clock inputs. -/

namespace Paper7.HamiltonianReach

open MatchingPermutation HamiltonianWitness

variable {E : Type} {N : ℕ}

def rows (src : E → Fin N) (incoming : Fin N → List E) (z : E → Bool)
    (r : Fin N → Bool) : Fin N → Bool := fun v =>
  r v || (incoming v).any (fun e => r (src e) && z e)

def reach (src : E → Fin N) (incoming : Fin N → List E) (root : Fin N)
    (z : E → Bool) : ℕ → Fin N → Bool
  | 0 => fun v => decide (v=root)
  | t+1 => rows src incoming z (reach src incoming root z t)

theorem reach_iff (src dst : E → Fin N) (incoming : Fin N → List E)
    (hin : ∀ v e, e∈incoming v ↔ dst e=v) (root : Fin N)
    (z : E → Bool) (hz : Cover src dst z) (t : ℕ) (v : Fin N) :
    reach src incoming root z t v=true ↔ ∃ j≤t, (perm src dst z hz ^ j) root=v := by
  induction t generalizing v with
  | zero =>
    simp [reach,eq_comm]
  | succ t ih =>
    simp only [reach,rows,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (⟨j,hj,he⟩ | ⟨e,hmem,⟨j,hj,he⟩,hez⟩)
      · exact ⟨j,by omega,he⟩
      · refine ⟨j+1,by omega,?_⟩
        rw [pow_succ',Equiv.Perm.mul_apply,he]
        change dst (chosen src dst z hz (src e))=v
        rw [← chosen_unique src dst z hz (src e) e ⟨rfl,hez⟩]
        exact (hin v e).mp hmem
    · rintro ⟨j,hj,he⟩
      rcases j with _ | j
      · exact Or.inl ⟨0,Nat.zero_le _,he⟩
      · right
        let u := (perm src dst z hz ^ j) root
        let e := chosen src dst z hz u
        have hs := chosen_spec src dst z hz u
        have hd : dst e=v := by
          change perm src dst z hz u=v
          simpa only [pow_succ',Equiv.Perm.mul_apply] using he
        exact ⟨e,(hin v e).mpr hd,⟨j,by omega,hs.1.symm⟩,hs.2⟩

theorem all_reached (src dst : E → Fin N) (incoming : Fin N → List E)
    (hin : ∀ v e, e∈incoming v ↔ dst e=v) (root : Fin N)
    (z : E → Bool) (hz : Cover src dst z) :
    (∀ v, reach src incoming root z (N-1) v=true) ↔
      (perm src dst z hz).IsCycleOn Set.univ := by
  constructor
  · intro h
    have hr (v : Fin N) : (perm src dst z hz).SameCycle root v := by
      obtain ⟨j,_,hj⟩ := (reach_iff src dst incoming hin root z hz (N-1) v).mp (h v)
      exact ⟨(j:ℤ),by simpa only [zpow_natCast] using hj⟩
    refine ⟨?_,?_⟩
    · exact ⟨fun _ _ => trivial,fun _ _ _ _ h => (perm src dst z hz).injective h,
        fun v _ => ⟨(perm src dst z hz).symm v,trivial,(perm src dst z hz).apply_symm_apply v⟩⟩
    · intro a _ b _
      exact (hr a).symm.trans (hr b)
  · intro h v
    apply (reach_iff src dst incoming hin root z hz (N-1) v).mpr
    let j := HamiltonianClock.position (perm src dst z hz) root h v
    have hj : j<N := by simpa using HamiltonianClock.position_lt (perm src dst z hz) root h v
    exact ⟨j,by omega,HamiltonianClock.orbit_position (perm src dst z hz) root h v⟩

#print axioms reach_iff
#print axioms all_reached

end Paper7.HamiltonianReach
