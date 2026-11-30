import Paper7.FourCloneMomentFocus

/-! Every port of the triangle replacement is one incidence of its
base cubic graph. Enumerating the three incident darts at each base
vertex supplies the triangle's three names. Its exterior key is the
actual original base edge, with exactly its two endpoint incidences. -/
noncomputable section
namespace Paper7.FourCloneMoment.Triangles
open MainClonedCNF
open scoped Classical BigOperators
variable {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
abbrev Vertex (W:Type):=W×Fin 3
def incidence:(H×Bool)≃((w:W)×EndpointSlot H w) where
  toFun z:=if z.2 then ⟨z.1.val.2,.inr ⟨z.1.val,Finset.mem_filter.mpr ⟨z.1.property,rfl⟩⟩⟩ else
    ⟨z.1.val.1,.inl ⟨z.1.val,Finset.mem_filter.mpr ⟨z.1.property,rfl⟩⟩⟩
  invFun z:=match z.2 with
    | .inl e=>(⟨e.val,(Finset.mem_filter.mp e.property).1⟩,false)
    | .inr e=>(⟨e.val,(Finset.mem_filter.mp e.property).1⟩,true)
  left_inv :=by rintro ⟨e,b⟩;cases b <;>rfl
  right_inv :=by
    rintro ⟨w,e⟩;rcases e with ⟨e,he⟩|⟨e,he⟩ <;> obtain ⟨_,rfl⟩:=Finset.mem_filter.mp he <;>rfl
def index:(H×Bool)≃Vertex W:=
  ((incidence H).trans (Equiv.sigmaCongrRight (edgeNumber H reg))).trans (Equiv.sigmaEquivProd _ _)
def key (v:Vertex W):H:=((index H reg).symm v).1
def outer (e:H):Vertex W×Vertex W:=(index H reg (e,false),index H reg (e,true))
omit [Fintype W] in
theorem both (e:H):key H reg (outer H reg e).1=e ∧ key H reg (outer H reg e).2=e:=by simp [key,outer]
omit [Fintype W] in
theorem sides (e:H):(outer H reg e).1.1=e.val.1 ∧ (outer H reg e).2.1=e.val.2:=⟨rfl,rfl⟩
omit [Fintype W] in
theorem onto:Function.Surjective (key H reg):=fun e=>⟨(outer H reg e).1,(both H reg e).1⟩
def twoEnds (e:H):{v:Vertex W//key H reg v=e}≃Bool where
  toFun v:=((index H reg).symm v.val).2
  invFun b:=⟨index H reg (e,b),by simp [key]⟩
  left_inv v:=by apply Subtype.ext;apply (index H reg).symm.injective;rw [Equiv.symm_apply_apply];exact Prod.ext v.property.symm rfl
  right_inv b:=by simp
theorem perfect:Label.twoPins (key H reg):=by
  intro e
  have full:Fintype.card {v:Vertex W//key H reg v=e}=2:=(Fintype.card_congr (twoEnds H reg e)).trans Fintype.card_bool
  simpa only [Fintype.card_subtype] using full.le
def inside (v:Vertex W):Vertex W×Vertex W:=(v,(v.1,v.2+1))
def innerEdges:Finset (Vertex W×Vertex W):=Finset.univ.image (inside (W:=W))
def outerEdges:Finset (Vertex W×Vertex W):=Finset.univ.image (outer H reg)
def graph:Finset (Vertex W×Vertex W):=innerEdges (W:=W)∪outerEdges H reg
theorem apart (simple:∀e:H,e.val.1≠e.val.2):Disjoint (innerEdges (W:=W)) (outerEdges H reg):=by
  apply Finset.disjoint_left.mpr;intro u h hy
  obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨e,_,same⟩:=Finset.mem_image.mp hy
  exact simple e (((sides H reg e).1.symm.trans (congrArg (fun z:Vertex W×Vertex W=>z.1.1) same)).trans
    ((congrArg (fun z:Vertex W×Vertex W=>z.2.1) same).symm.trans (sides H reg e).2))
omit [Fintype W] in
theorem distinct_out:Function.Injective (outer H reg):=by
  intro e f equal
  exact congrArg Prod.fst ((index H reg).injective (congrArg Prod.fst equal))
omit [Fintype W] [DecidableEq W] in
theorem distinct_in:Function.Injective (inside (W:=W)):=fun _ _ equal=>congrArg Prod.fst equal
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.Triangles.perfect
#print axioms Paper7.FourCloneMoment.Triangles.apart
