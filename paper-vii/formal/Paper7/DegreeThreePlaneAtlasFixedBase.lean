import Paper7.DegreeThreePlaneAtlasFixedClause
import Paper7.DegreeThreePlaneOuterAssignment

/-! Every actual fixed edge of the original named graph has a path with only
temporary internal vertices in the assembled coordinate atlas. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)
abbrev named (v:Base.Vertex n m):Name T:=assign T live (.base v)

private theorem start (hn:0<n):(Base.ids n m).symm 0=Base.variable_ ⟨0,hn⟩ 0:=by
  apply (Base.ids n m).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rfl

theorem variable_ (hm:0<m) (v:Fin n) (i:Fin 2):
    Reach T (named T live (Base.variable_ v i)) (named T live (Base.next (fun _=>0) (Base.variable_ v i))):=by
  fin_cases i
  · change Reach T (named T live (Base.variable_ v 0)) (named T live (Base.next (fun _=>0) (Base.variable_ v 0)))
    rw [Base.variable_next];exact block T live v
  · change Reach T (named T live (Base.variable_ v 1)) (named T live (Base.next (fun _=>0) (Base.variable_ v 1)))
    rw [Base.variable_exit]
    by_cases next:v.val+1<n
    · rw [Base.afterVariable,dif_pos next]
      exact between_blocks T live (v:=v) (w:=⟨v.val+1,next⟩) rfl
    · rw [Base.afterVariable,dif_neg next,dif_pos hm]
      exact first_clause T live v (by have:=v.isLt;omega) hm

theorem clause_ (c:Fin m) (i:Fin 12) (two:i≠2) (four:i≠4):
    Reach T (named T live (Base.clause c i)) (named T live (Base.next (fun _=>0) (Base.clause c i))):=by
  by_cases last_:i=5
  · subst i;rw [Base.clause_exit]
    by_cases next:c.val+1<m
    · rw [Base.afterClause,dif_pos next];exact clause_next T (c:=c) (d:=⟨c.val+1,next⟩) rfl
    · rw [Base.afterClause,dif_neg next];exact clause_last T c (by have:=c.isLt;omega)
  · rw [Base.clause_at _ c i last_];exact main_ T c i two four last_

theorem connector (hm:0<m) (i:Fin 3):
    Reach T (named T live (Base.connector i)) (named T live (Base.next (fun _=>0) (Base.connector i))):=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change Reach T (named T live (Base.connector 2)) (named T live (Base.next (fun _=>0) (Base.connector 2)))
    have hn:0<n:=Nat.zero_lt_of_lt (T.owner ⟨0,hm⟩ 0).isLt
    rw [Base.connector_last,start hn]
    exact top_link T live ⟨0,hn⟩ rfl
  · rw [Base.connector_next];exact top_edge T j

theorem original (hm:0<m) (e:Base.Edge n m) (keep:∀l,e≠(Base.wired n m).signal l):
    Reach T (assign T live (.base ((Base.graph n m).src e))) (assign T live (.base ((Base.graph n m).dst e))):=by
  rcases e with (⟨v,i⟩ | (⟨c,i⟩ | j)) | (v | ⟨c,j⟩)
  · exact variable_ T live hm v i
  · apply clause_ T live c i
    · rintro rfl;exact keep (.inr (c,1)) rfl
    · rintro rfl;exact keep (.inr (c,2)) rfl
  · exact connector T live hm j
  · exact False.elim (keep (.inl v) rfl)
  · exact alt T c j (by rintro rfl;exact keep (.inr (c,0)) rfl)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed.original

