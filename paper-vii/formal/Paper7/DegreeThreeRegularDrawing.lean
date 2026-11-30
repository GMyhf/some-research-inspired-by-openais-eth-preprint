import Paper7.DegreeThreeRegularMesh
import Paper7.DegreeThreeRegularFan

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
open Mesh Regular.Fan
open scoped Classical
variable {V E:Type} {G:Graph V E} {D:Drawing G} {c:Fin 3→V} (H:Contacts D c)
def count_ (n:E→ℕ):E⊕Fin 3→ℕ:=Sum.elim n (fun _=>0)
def nodes (n:E→ℕ):Node (V⊕Fin 1) (count_ n)≃(Node V n⊕Fin 1) where
  toFun
    | .inl (.inl v)=>.inl (.inl v)
    | .inl (.inr i)=>.inr i
    | .inr ⟨.inl e,j⟩=>.inl (.inr ⟨e,j⟩)
    | .inr ⟨.inr _,j⟩=>Fin.elim0 j
  invFun
    | .inl (.inl v)=>.inl (.inl v)
    | .inl (.inr ⟨e,j⟩)=>.inr ⟨.inl e,j⟩
    | .inr i=>.inl (.inr i)
  left_inv:=by rintro ((v|i)|⟨e|j,k⟩);rfl;rfl;rfl;exact Fin.elim0 k
  right_inv:=by rintro ((v|⟨e,j⟩)|i) <;>rfl
def arcs (n:E→ℕ):Arc (count_ n)≃(Arc n⊕Fin 3) where
  toFun
    | ⟨.inl e,j⟩=>.inl ⟨e,j⟩
    | ⟨.inr k,_⟩=>.inr k
  invFun
    | .inl ⟨e,j⟩=>⟨.inl e,j⟩
    | .inr k=>⟨.inr k,0⟩
  left_inv:=by rintro ⟨e|k,j⟩;rfl;exact congrArg (Sigma.mk _) (Subsingleton.elim (0:Fin 1) j)
  right_inv:=by rintro (⟨e,j⟩|k) <;>rfl
def position:Node (V⊕Fin 1) (count_ D.bends)→Point:=
  (Sum.elim D.pos (fun _=>apex H))∘(nodes D.bends)
theorem distinct (v:Node V D.bends):D.pos v≠apex H:=by
  intro eq;have h:=H.below v;rw [eq] at h;exact (apex_above H).not_ge h
theorem position_injective:Function.Injective (position H):=by
  refine Function.Injective.comp ?_ (nodes D.bends).injective
  rintro (v|i) (w|j) h
  · exact congrArg Sum.inl (D.unique_ h)
  · exact (distinct H v h).elim
  · exact (distinct H w h.symm).elim
  · exact congrArg Sum.inr (Subsingleton.elim _ _)
theorem old_start (e:E) (i:Fin (D.bends e+1)):
    position H (start (graph G c) (count_ D.bends) ⟨.inl e,i⟩)=D.pos (start G D.bends ⟨e,i⟩):=by
  refine Fin.cases ?_ (fun j=>?_) i <;>rfl
theorem old_stop (e:E) (i:Fin (D.bends e+1)):
    position H (stop (graph G c) (count_ D.bends) ⟨.inl e,i⟩)=D.pos (stop G D.bends ⟨e,i⟩):=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [stop,count_,Sum.elim_inl,Fin.lastCases_last];rfl
  · simp only [stop,Fin.lastCases_castSucc];rfl
def drawn:Drawing (graph G c):=by
  apply Trace.drawing (A:=joined H)
  refine ⟨count_ D.bends,position H,position_injective H,?_,(arcs D.bends).toEmbedding,?_⟩
  · intro v;change (joined H).vertex (Sum.elim D.pos (fun _=>apex H) ((nodes D.bends) v))
    cases (nodes D.bends) v with
    | inl x=>exact .inl ⟨x,rfl⟩
    | inr i=>exact .inr rfl
  · rintro ⟨e|j,i⟩
    · left;exact ⟨(old_start H e i).symm,(old_stop H e i).symm⟩
    · have eq:i=0:=@Subsingleton.elim (Fin 1) inferInstance i 0;subst i
      have local_end (j:Fin 3):
          position H (stop (graph G c) (count_ D.bends) ⟨.inr j,0⟩)=
            position H (.inl ((graph G c).dst (.inr j))):=by
        change position H (Fin.lastCases _ _ (Fin.last 0))=_
        rw [Fin.lastCases_last]
      fin_cases j
      · right;rw [local_end];exact ⟨(H.foot 0).symm,rfl⟩
      · left;rw [local_end];exact ⟨(H.foot 1).symm,rfl⟩
      · right;rw [local_end];exact ⟨(H.foot 2).symm,rfl⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof.drawn
