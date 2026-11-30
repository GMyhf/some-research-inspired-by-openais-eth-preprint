import Paper7.FourCloneMomentOriginalFile

/-! Encode inner edges by their source corner and exterior edges by
their original base-edge number. Compute both edge-list factors from
the reconstructed array in the four-clone file. The decoding side
uses only the public all-false file and the two observed word arrays. -/
noncomputable section
namespace Paper7.FourCloneMoment.Triangles
open CNF Label OriginalFile FinitePrecision Locations NativeNetwork
open scoped Classical BigOperators Polynomial
variable {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
variable (simple:∀e:H,e.val.1≠e.val.2)
def fromCode:(Vertex W⊕H)→graph H reg
  | .inl v=>⟨inside v,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)⟩
  | .inr e=>⟨outer H reg e,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)⟩
def toCode (z:graph H reg):Vertex W⊕H:=
  if z.val.1.1=z.val.2.1 then .inl z.val.1 else .inr (key H reg z.val.1)
def graphIds:(graph H reg)≃(Vertex W⊕H) where
  toFun:=toCode H reg
  invFun:=fromCode H reg
  left_inv z:=by
    obtain ⟨z,h⟩:=z;rcases Finset.mem_union.mp h with h|h
    · obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h;apply Subtype.ext;simp [toCode,inside,fromCode]
    · obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp h;apply Subtype.ext
      simp only [toCode,(sides H reg e).1,(sides H reg e).2,if_neg (simple e),(both H reg e).1,fromCode]
  right_inv z:=by
    rcases z with v|e
    · simp [fromCode,toCode,inside]
    · simp only [fromCode,toCode,(sides H reg e).1,(sides H reg e).2,if_neg (simple e),(both H reg e).1]
variable {nw ne:ℕ} (vertices:W≃Fin nw) (edges:H≃Fin ne)
abbrev vertexIds:=Codes.pair vertices (Equiv.refl (Fin 3))
abbrev edgeIds:=(graphIds H reg simple).trans (Codes.sum_ (vertexIds vertices) edges)
abbrev G:=graph H reg
abbrev cubic_:=cubic H reg simple
variable {f:(Word (precision (graph H reg)))[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:Vertex W→Bool)
  (large:4≤PermissionSchedule.appendixDepth (inputSize (graph H reg)))
abbrev key_:=key H reg
abbrev recovered:=restored (G H reg) (key_ H reg) (cubic_ H reg simple) (vertexIds vertices) (edgeIds H reg simple vertices edges) edges hf σ large
include hd in
theorem observed:recovered H reg simple vertices edges hf σ large=σ:=
  signs _ _ _ _ _ _ hf hd σ large (perfect H reg)
include hd in
theorem counted_reads:
    let v:=recovered H reg simple vertices edges hf σ large
    NativeNetwork.contraction (CNF.network (G H reg) (cubic_ H reg simple) ℤ σ)=
      ((edgePass innerEdges v && edgePass (outerEdges H reg) v).toNat:ℤ):=by
  dsimp only;rw [observed H reg simple vertices edges hf hd σ large];exact counted H reg simple σ
include hd in
theorem neutral_interface:
    let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple
    let vi:=vertexIds vertices;let ei:=edgeIds H reg simple vertices edges;let neutral:=fun _:Vertex W=>false
    interpret gr deg neutral (board (f:=f) gr key deg vi ei edges neutral) (places gr key deg vi ei edges neutral)
      (symbols gr key deg vi ei edges) (record gr key deg vi ei edges neutral)
      (base gr key deg vi ei edges hf σ) (values gr key deg vi ei edges hf σ large)=σ:=
  observed H reg simple vertices edges hf hd σ large
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.Triangles.counted_reads
#print axioms Paper7.FourCloneMoment.Triangles.neutral_interface
