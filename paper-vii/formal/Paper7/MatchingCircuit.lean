import Paper7.ExactOneCircuit
import Paper7.MatchingCNF
import Paper7.HamiltonianReachCircuit

/-! Linear Boolean selection checks and a deterministic O(N^3)
Hamiltonian support verifier on the complete directed graph. -/

namespace Paper7.MatchingCircuit

open TruthComposition MatchingPermutation

variable {E : Type} [DecidableEq E] {N : ℕ}

def localCheck (out incoming : Fin N → List E) (v : Fin N) : Circuit E :=
  combine (· && ·) (ExactOneCircuit.compile (out v)) (ExactOneCircuit.compile (incoming v))

def compile (out incoming : Fin N → List E) : Circuit E :=
  all (List.ofFn (localCheck out incoming))

theorem compile_correct (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (z : E → Bool) : (compile out incoming).eval z=true ↔ Cover src dst z := by
  simp only [compile,all_eval,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    localCheck,combine_eval,Bool.and_eq_true,ExactOneCircuit.compile_correct,hout,hin]
  exact forall_and

theorem compile_length (out incoming : Fin N → List E) :
    (compile out incoming).length≤
      5*(∑ v, (out v).length)+5*(∑ v, (incoming v).length)+6*N+1 := by
  have h : (∑ v, (localCheck out incoming v).length)≤
      ∑ v, (5*(out v).length+5*(incoming v).length+5) := by
    apply Finset.sum_le_sum
    intro v _
    have ho := ExactOneCircuit.compile_length (out v)
    have hi := ExactOneCircuit.compile_length (incoming v)
    simp only [localCheck,combine_length]
    omega
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  simp only [compile,all_length,List.map_ofFn,List.sum_ofFn,Function.comp_def,List.length_ofFn]
  omega

def hamiltonian (src : E → Fin N) (out incoming : Fin N → List E) (root : Fin N) : Circuit E :=
  combine (· && ·) (compile out incoming) (HamiltonianReachCircuit.finish src incoming root)

theorem hamiltonian_correct (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (z : E → Bool) : (hamiltonian src out incoming root).eval z=true ↔
      ∃ hz : Cover src dst z, (perm src dst z hz).IsCycleOn Set.univ := by
  rw [hamiltonian,combine_eval,Bool.and_eq_true,compile_correct src dst out incoming hout hin,
    HamiltonianReachCircuit.finish_correct]
  constructor
  · rintro ⟨hz,hr⟩
    exact ⟨hz,(HamiltonianReach.all_reached src dst incoming hin root z hz).mp hr⟩
  · rintro ⟨hz,hr⟩
    exact ⟨hz,(HamiltonianReach.all_reached src dst incoming hin root z hz).mpr hr⟩

theorem hamiltonian_length (src : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) :
    (hamiltonian src out incoming root).length≤
      5*(∑ v, (out v).length)+5*(∑ v, (incoming v).length)+10*N+3+
        (N-1)*(7*(∑ v, (incoming v).length)+5*N) := by
  have h := compile_length out incoming
  simp only [hamiltonian,combine_length,HamiltonianReachCircuit.finish_length]
  omega

theorem graph_lengths (G : Fin N → Fin N → Bool) :
    (∑ v, (GraphEdgeLists.out G v).length)≤N^2 ∧
      (∑ v, (GraphEdgeLists.incoming G v).length)≤N^2 := by
  constructor
  · calc
      _≤∑ _v : Fin N, N := Finset.sum_le_sum (fun v _ => by
        simpa only [GraphEdgeLists.out,List.length_finRange] using
          List.length_filterMap_le (fun w => if h : G v w=true then
            some (⟨(v,w),h⟩ : PermanentEncoding.Edge G) else none) (List.finRange N))
      _=N^2 := by simp [pow_two]
  · calc
      _≤∑ _v : Fin N, N := Finset.sum_le_sum (fun v _ => by
        simpa only [GraphEdgeLists.incoming,List.length_finRange] using
          List.length_filterMap_le (fun w => if h : G w v=true then
            some (⟨(w,v),h⟩ : PermanentEncoding.Edge G) else none) (List.finRange N))
      _=N^2 := by simp [pow_two]

theorem actual_cubic (G : Fin N → Fin N → Bool) (root : Fin N) :
    (hamiltonian (PermanentEncoding.src G) (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G) root).length≤40*(N+1)^3 := by
  have h := hamiltonian_length (PermanentEncoding.src G) (GraphEdgeLists.out G)
    (GraphEdgeLists.incoming G) root
  obtain ⟨ho,hi⟩ := graph_lengths G
  have hm := Nat.mul_le_mul (Nat.sub_le N 1) (show
    7*(∑ v, (GraphEdgeLists.incoming G v).length)+5*N≤7*N^2+5*N by omega)
  nlinarith

#print axioms compile_correct
#print axioms compile_length
#print axioms hamiltonian_correct
#print axioms hamiltonian_length
#print axioms actual_cubic

end Paper7.MatchingCircuit
