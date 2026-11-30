import Paper7.PermanentEncoding

/-! Computable incident lists and the complete arc list of an actual
Boolean adjacency matrix. No abstract enumeration oracle is supplied. -/

namespace Paper7.GraphEdgeLists

open PermanentEncoding

variable {N : ℕ}

def out (G : Fin N → Fin N → Bool) (v : Fin N) : List (Edge G) :=
  (List.finRange N).filterMap (fun w => if h : G v w=true then some ⟨(v,w),h⟩ else none)

def incoming (G : Fin N → Fin N → Bool) (v : Fin N) : List (Edge G) :=
  (List.finRange N).filterMap (fun w => if h : G w v=true then some ⟨(w,v),h⟩ else none)

theorem mem_out (G : Fin N → Fin N → Bool) (v : Fin N) (e : Edge G) :
    e∈out G v ↔ src G e=v := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := List.mem_filterMap.mp h
    split at hw <;> rename_i hh
    · have he := Option.some.inj hw
      exact (congrArg (src G) he).symm
    · contradiction
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨dst G e,List.mem_finRange _,?_⟩
    have he : G v (dst G e)=true := by rw [← h]; exact e.property
    rw [dif_pos he]
    congr 1
    apply Subtype.ext
    exact Prod.ext h.symm rfl

theorem mem_incoming (G : Fin N → Fin N → Bool) (v : Fin N) (e : Edge G) :
    e∈incoming G v ↔ dst G e=v := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := List.mem_filterMap.mp h
    split at hw <;> rename_i hh
    · have he := Option.some.inj hw
      exact (congrArg (dst G) he).symm
    · contradiction
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨src G e,List.mem_finRange _,?_⟩
    have he : G (src G e) v=true := by rw [← h]; exact e.property
    rw [dif_pos he]
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl h.symm

def all (G : Fin N → Fin N → Bool) : List (Edge G) := (List.finRange N).flatMap (out G)

theorem mem_all (G : Fin N → Fin N → Bool) (e : Edge G) : e∈all G := by
  exact List.mem_flatMap.mpr ⟨src G e,List.mem_finRange _,(mem_out G _ e).mpr rfl⟩

theorem all_length (G : Fin N → Fin N → Bool) (h : ∀ v, (out G v).length≤3) :
    (all G).length≤3*N := by
  have he := MatchingCNF.flatMap_length_bound (List.finRange N) (out G) 3 (fun v _ => h v)
  simpa only [all,List.length_finRange,Nat.mul_comm] using he

#print axioms mem_out
#print axioms mem_incoming
#print axioms mem_all
#print axioms all_length

end Paper7.GraphEdgeLists
