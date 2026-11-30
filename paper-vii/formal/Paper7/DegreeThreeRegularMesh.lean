import Paper7.DegreeThreeRegularRoof
import Paper7.DegreeThreePlaneOuterTrace
import Paper7.DegreeThreePlaneMeshShift

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
open Mesh
open scoped Classical
variable {V E:Type} {G:Graph V E} (D:Drawing G)
structure Contacts (D:Drawing G) (c:Fin 3→V) where
  h:ℤ
  below:∀v,(D.pos v).2≤h
  foot:∀j,D.pos (.inl (c j))=floor_ h (seat j)
variable {D} {c:Fin 3→V} (H:Contacts D c)
def apex:Point:=cap H.h 350
def foot (j:Fin 3):Point:=floor_ H.h (seat j)
theorem foot_old (j:Fin 3):(Layout.drawing D).vertex (foot H j):=⟨.inl (c j),H.foot j⟩
theorem old_low (i:Arc D.bends) {p:RealPoint} (h:On ((Layout.drawing D).s i) ((Layout.drawing D).d i) p):p.2≤(H.h:ℝ):=
  Mesh.upper .y (H.below _) (H.below _) h
theorem apex_above: H.h<(apex H).2:=by change H.h<H.h+1;omega
theorem separate_old (i:Arc D.bends) (j:Fin 3) {p:RealPoint}
    (left:On ((Layout.drawing D).s i) ((Layout.drawing D).d i) p) (right:On (foot H j) (apex H) p):
    At p ((Layout.drawing D).s i) ((Layout.drawing D).d i) ∧ At p (foot H j) (apex H):=by
  have eq:=touch (old_low H i left) right
  refine ⟨?_,.inl eq⟩;rw [eq]
  exact (Layout.drawing D).clear i _ (foot_old H j) (eq ▸ left)
def joined:Layout (Arc D.bends⊕Fin 3) where
  vertex p:=(Layout.drawing D).vertex p ∨ p=apex H
  s:=Sum.elim (Layout.drawing D).s (foot H)
  d:=Sum.elim (Layout.drawing D).d (fun _=>apex H)
  endpoints:=by
    rintro (i|j)
    · obtain ⟨a,b,ne⟩:=(Layout.drawing D).endpoints i;exact ⟨.inl a,.inl b,ne⟩
    · refine ⟨.inl (foot_old H j),.inr rfl,?_⟩
      intro eq;have y:=congrArg Prod.snd eq;change H.h=H.h+1 at y;omega
  clear:=by
    rintro (i|j) p (old|rfl) line
    · exact (Layout.drawing D).clear i p old line
    · have low_:=old_low H i line
      have high: (H.h:ℝ)<(apex H).2:=by exact_mod_cast apex_above H
      exact (not_lt_of_ge low_ high).elim
    · obtain ⟨v,rfl⟩:=old
      exact .inl (touch (by change ((D.pos v).2:ℝ)≤H.h;exact_mod_cast H.below v) line)
    · exact .inr rfl
  separate:=by
    rintro (i|i) (j|j) ne p left right
    · exact (Layout.drawing D).separate i j (fun e=>ne (congrArg Sum.inl e)) p left right
    · exact separate_old H i j left right
    · exact (separate_old H j i right left).symm
    · have diff:seat i≠seat j:=fun h=>ne (congrArg Sum.inr (seats h))
      have eq:=meet diff left right
      exact ⟨.inr eq,.inr eq⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularRoof.joined
