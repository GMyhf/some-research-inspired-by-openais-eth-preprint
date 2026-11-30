import Paper7.FourCloneMomentExterior
import Paper7.FourCloneMomentOriginalIncidence

/-! The graph supplied to the original four-clone formula is the
triangle replacement itself. Its internal three-cycles and external
matching give cubic degree and two edge-list factors for the ordinary
cover count. -/
noncomputable section
namespace Paper7.FourCloneMoment.Triangles
open MainClonedCNF
open scoped Classical BigOperators
variable {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
def back (v:Vertex W):Vertex W:=(v.1,v.2-1)
theorem interior (v:Vertex W):GraphCutMoments.degree (innerEdges (W:=W)) v=2:=by
  have out:(innerEdges.filter (fun z=>z.1=v))={inside v}:=by
    ext z;constructor
    · intro h;rcases Finset.mem_filter.mp h with ⟨mem,s⟩;rcases Finset.mem_image.mp mem with ⟨p,_,rfl⟩
      exact Finset.mem_singleton.mpr (congrArg inside s)
    · intro h;rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,rfl⟩
  have inn:(innerEdges.filter (fun z=>z.2=v))={inside (back v)}:=by
    ext z;constructor
    · intro h;rcases Finset.mem_filter.mp h with ⟨mem,s⟩;rcases Finset.mem_image.mp mem with ⟨p,_,rfl⟩
      apply Finset.mem_singleton.mpr;apply congrArg inside
      rw [←s];simp [inside,back]
    · intro h;rcases Finset.mem_singleton.mp h with rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,by simp [back,inside]⟩
  simp [GraphCutMoments.degree,out,inn]
omit [Fintype W] in
theorem exterior_degree (v:Vertex W):GraphCutMoments.degree (outerEdges H reg) v=1:=by
  obtain ⟨⟨e,b⟩,rfl⟩:=(index H reg).surjective v
  let match_:=outerEdges H reg;let outer_:=outer H reg
  have left (z:Vertex W×Vertex W):z∈match_.filter (fun t=>t.1=index H reg (e,b)) ↔ z=outer_ e ∧ b=false:=by
    constructor
    · intro h;rcases Finset.mem_filter.mp h with ⟨m,side⟩;rcases Finset.mem_image.mp m with ⟨f,_,rfl⟩
      have eq_:(f,false)=(e,b):=(index H reg).injective side
      exact ⟨congrArg outer_ (congrArg Prod.fst eq_),(congrArg Prod.snd eq_).symm⟩
    · rintro ⟨rfl,rfl⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,rfl⟩
  have right (z:Vertex W×Vertex W):z∈match_.filter (fun t=>t.2=index H reg (e,b)) ↔ z=outer_ e ∧ b=true:=by
    constructor
    · intro h;rcases Finset.mem_filter.mp h with ⟨m,side⟩;rcases Finset.mem_image.mp m with ⟨f,_,rfl⟩
      have eq_:(f,true)=(e,b):=(index H reg).injective side
      exact ⟨congrArg outer_ (congrArg Prod.fst eq_),(congrArg Prod.snd eq_).symm⟩
    · rintro ⟨rfl,rfl⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,rfl⟩
  have l:match_.filter (fun t=>t.1=index H reg (e,b))=(if b then ∅ else {outer_ e}):=by ext z;rw [left];cases b <;>simp
  have r:match_.filter (fun t=>t.2=index H reg (e,b))=(if b then {outer_ e} else ∅):=by ext z;rw [right];cases b <;>simp
  unfold GraphCutMoments.degree;change (match_.filter _).card+(match_.filter _).card=_
  rw [l,r];cases b <;>simp
theorem cubic (simple:∀e:H,e.val.1≠e.val.2) (v:Vertex W):GraphCutMoments.degree (graph H reg) v=3:=by
  have d:=apart H reg simple
  have one:=exterior_degree H reg v;have two:=interior v
  unfold GraphCutMoments.degree at one two ⊢;simp only [graph,Finset.filter_union]
  rw [Finset.card_union_of_disjoint (d.mono (Finset.filter_subset ..) (Finset.filter_subset ..)),
      Finset.card_union_of_disjoint (d.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  omega
def edgePass (E:Finset (Vertex W×Vertex W)) (σ:Vertex W→Bool):Bool:=E.toList.all (fun e=>σ e.1||σ e.2)
omit [Fintype W] [DecidableEq W] in
theorem scan (E:Finset (Vertex W×Vertex W)) (σ:Vertex W→Bool):edgePass E σ=true ↔ PinnedCNF.AllEdges E σ:=by
  simp [edgePass,List.all_eq_true,PinnedCNF.AllEdges]
theorem factorize (σ:Vertex W→Bool):
    PinnedCNF.AllEdges (graph H reg) σ ↔ (edgePass innerEdges σ && edgePass (outerEdges H reg) σ)=true:=by
  simp only [Bool.and_eq_true,scan,PinnedCNF.AllEdges,graph,Finset.mem_union]
  constructor
  · intro ok;exact ⟨fun e h=>ok e (Or.inl h),fun e h=>ok e (Or.inr h)⟩
  · rintro ⟨i,o⟩ e (t|t);exact i e t;exact o e t
theorem counted (simple:∀e:H,e.val.1≠e.val.2) (σ:Vertex W→Bool):
    NativeNetwork.contraction (CNF.network (graph H reg) (cubic H reg simple) ℤ σ)=
      ((edgePass innerEdges σ && edgePass (outerEdges H reg) σ).toNat:ℤ):=by
  rw [CNF.contraction_exact,MainClonedCNF.modelCount_cloned,PinnedCNF.count_eq_indicator,factorize]
  cases edgePass innerEdges σ <;>cases edgePass (outerEdges H reg) σ <;>simp
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.Triangles.cubic
#print axioms Paper7.FourCloneMoment.Triangles.counted
