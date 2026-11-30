import Paper7.DegreeThreePlaneLineTails
import Paper7.DegreeThreePendingSimple

/-! A pair of remaining parallel arcs must descend from an unresolved
old pair. All new arcs of a ladder have unique endpoints, and both
selected edge names have disappeared when the step returns. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
open scoped Classical
variable {V E L:Type}
def Covers (G:Graph V E) (c:E→Prop):Prop:=∀e f,G.src e=G.src f→G.dst e=G.dst f→e=f ∨ c e ∨ c f
theorem mono {G:Graph V E} {p q:E→Prop} (h:Covers G p) (imp:∀e,p e→q e):Covers G q:=by
  intro e f s t;exact (h e f s t).imp id (Or.imp (imp e) (imp f))

def image {D:Type} (ext:E→D) (b:E→Prop) (y:D):Prop:=∃e,b e ∧ y=ext e
theorem image_trans {D F:Type} (f:E→D) (g:D→F) (p:E→Prop) {y:F} (h:image g (image f p) y):
    image (g∘f) p y:=by obtain ⟨_,⟨e,h,rfl⟩,eq⟩:=h;exact ⟨e,h,eq⟩

def marks (W:Wired L) (ps:List (Wired.Pair L)) (b:W.E→Prop) (e:W.E):Prop:=W.Touches ps e ∨ b e

theorem step (W:Wired L) (p:Wired.Pair L) (ps:List (Wired.Pair L)) (b:W.E→Prop)
    (front back:Bool) (h:Covers W.G (marks W (p::ps) b)):
    Covers (W.step p).G (marks (W.step p) ps (image (Tails.step _ _ (LineTails.side W p front back)) b)):=by
  rintro (e|i) (f|j) hs hd
  · rcases h e.val f.val (Sum.inl.inj hs) (Sum.inl.inj hd) with same|he|hf
    · exact .inl (congrArg Sum.inl (Subtype.ext same))
    · right;left
      rcases he with he|he
      · exact .inl (W.retained_touches p ps e he)
      · exact .inr ⟨e.val,he,by simp only [Tails.step,dif_neg e.property.1,dif_neg e.property.2]⟩
    · right;right
      rcases hf with hf|hf
      · exact .inl (W.retained_touches p ps f hf)
      · exact .inr ⟨f.val,hf,by simp only [Tails.step,dif_neg f.property.1,dif_neg f.property.2]⟩
  · exact .inl (XorGraph.new_only W.G _ _ (.inl e) j hs hd)
  · exact .inl (XorGraph.new_only W.G _ _ (.inl f) i hs.symm hd.symm).symm
  · exact .inl (XorGraph.new_only W.G _ _ (.inr i) j hs hd)

theorem run (W:Wired L) (front back:Bool) (p:Wired.Pair L) (ps:List (Wired.Pair L)) (b:W.E→Prop)
    (h:Covers W.G (marks W (p::ps) b)):Covers (W.compile (p::ps)).G
      (image (LineTails.run W front back p ps).extent b):=by
  induction ps generalizing W p with
  | nil=>
    apply mono (step W p [] b front back h);intro e he
    rcases he with ⟨q,mem,_⟩|hb
    · cases mem
    · exact hb
  | cons q ps ih=>
    apply mono (ih (W.step p) q _ (step W p (q::ps) b front back h));intro e he
    obtain ⟨_,⟨x,hx,rfl⟩,eq⟩:=he
    exact ⟨x,hx,eq⟩

theorem line (W:Wired L) (front back:Bool) (ps:List (Wired.Pair L)) (ne:ps≠[]) (b:W.E→Prop)
    (h:Covers W.G (marks W ps b)):Covers (W.compile ps).G (image (LineTails.nonempty W front back ps ne).extent b):=by
  cases ps with
  | nil=>exact (ne rfl).elim
  | cons p ps=>exact run W front back p ps b h
end Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover.line
