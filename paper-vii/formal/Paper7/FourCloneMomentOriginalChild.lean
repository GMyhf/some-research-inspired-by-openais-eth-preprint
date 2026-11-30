import Paper7.FourCloneMomentFullPrice
import Paper7.FourCloneMomentAllModes

/-! The actual v9 four-clone source-child family on the triangle
replacement. The original paid local programs return the requested
canonical source scalars, and both terminal factors are obtained by
the corresponding public edge lists. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label Locations ModeLabels FinitePrecision NativePackets
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
variable (σ:V→Bool) (large:4≤PermissionSchedule.appendixDepth (inputSize G)) (pairs:twoPins key)
include large pairs in
theorem paid_baseline (g:Fin 64):
    (baseCode G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) g (precision G)).val=
      (zeroWords G key regular vertex edge external σ g:Word (precision G)):=by
  rw [paper_zero G key regular vertex edge external σ large pairs,Int.cast_natCast];exact base_val (R:=field G) G regular σ _ _ g (precision G)
include pairs in
theorem paid_singleton (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card):
    (momentCode G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) (precision G)
      (tag_ G key regular vertex edge external) t.1 t.2.2 b.val).val=(singleWords G key regular vertex edge external σ large t b:Word (precision G)):=by
  rw [paper_moment G key regular vertex edge external σ large pairs,Int.cast_natCast];exact moment_val (R:=field G) G regular σ _ _ (precision G) _ _ _ _
include large pairs in
theorem paid_background (k:Fin (B G key regular vertex edge external)) (u:Tile 0) (b:ℕ):
    let ρ:=fun _:V=>false;let s:=tag_ G key regular vertex edge external
    (momentCode G regular ρ (form G key regular vertex edge external ρ) (chart_ G key regular vertex edge external ρ) (precision G) s k u b).val=
      (known G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) (k,src s k u,u) b:Word (precision G)):=by
  let ρ:=fun _:V=>false;let s:=tag_ G key regular vertex edge external
  have miss:=(paper_geometry G key regular vertex edge external ρ large pairs).2.1
  have value:=public_background (R:=field G) G key regular (ids G vertex edge) (tape G key regular vertex edge external) σ k u b miss
  dsimp only
  rw [moment_val (R:=field G) G regular ρ _ _ (precision G) s,←value,Int.cast_natCast]
end Paper7.FourCloneMoment.OriginalFile
noncomputable section
namespace Paper7.FourCloneMoment.Triangles
open CNF Label OriginalFile NativeNetwork Locations PermissionSchedule
open scoped Classical BigOperators
variable {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
variable (simple:∀e:H,e.val.1≠e.val.2) {nw ne:ℕ} (vertices:W≃Fin nw) (edges:H≃Fin ne)
variable (σ:Vertex W→Bool) (large:4≤appendixDepth (inputSize (graph H reg)))
abbrev actualWords:=output (G H reg) (key_ H reg) (cubic_ H reg simple) (vertexIds vertices) (edgeIds H reg simple vertices edges) edges σ large
theorem original:
    let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple
    let vi:=vertexIds vertices;let ei:=edgeIds H reg simple vertices edges;let v:=actualWords H reg simple vertices edges σ large
    v=σ ∧ contraction (CNF.network gr deg ℤ σ)=((edgePass innerEdges v && edgePass (outerEdges H reg) v).toNat:ℤ) ∧
    (∑t,(pinSet gr key deg vi ei edges σ t).card)+64=Fintype.card (Vertex W)+64 ∧
    (2*inputSize gr=21*Fintype.card (Vertex W) ∧ M gr=24*Fintype.card (Vertex W) ∧ initialPrecision (Vertex W)=4*Fintype.card (Vertex W)+1) ∧
    allBits gr key deg vi ei edges σ≤bitCap (M gr):=by
  let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple
  let vi:=vertexIds vertices;let ei:=edgeIds H reg simple vertices edges
  have truth:=paper_pins gr key deg vi ei edges σ large (perfect H reg)
  refine ⟨truth,?_,Locations.count gr deg σ _ _,original_numbers gr deg,bit_work gr key deg vi ei edges σ large⟩
  change _=((edgePass innerEdges (output gr key deg vi ei edges σ large) && edgePass (outerEdges H reg) (output gr key deg vi ei edges σ large)).toNat:ℤ)
  rw [truth];exact counted H reg simple σ
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.Triangles.original
#print axioms Paper7.FourCloneMoment.OriginalFile.paid_singleton
