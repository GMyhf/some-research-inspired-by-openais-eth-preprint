import Paper7.FourCloneMomentCompletedPrice
import Paper7.FourCloneMomentPrefixWidth

/-! J8 and J9 on the actual triangle-replacement family. The positive
algorithm uses one chosen graph-only packing. The precision obstruction
uses every certified layout in the original orientation. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations SelectedRows
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B n:ℕ} (F:Packing (network G reg R σ) a B)
  (O:Ownership F 0 64) (s:Symbols B 64) (z:R) (β:Address s 0 n) (live:0<a) (pr:Printed O.tiles s)
include pr in
theorem linear_lower (side:64≤2^a) (cert:B*2^a≤3*M G) (p:ℕ) (small:p≤M G/12) (nilpotent:(2:R)^p=0):
    NativeDerivative.whole F O s live (Kernel.last a) β z=0:=by
  have bound:3*M G/2^a≤3*M G/64:=Nat.div_le_div_left side (by decide)
  have room:p≤M G/6-3*M G/2^a:=by omega
  exact low_precision G reg σ F O s live pr z β (M G) p (original_numbers G reg).2.1 cert room nilpotent
end Paper7.FourCloneMoment.OriginalFile
namespace Paper7.FourCloneMoment.Triangles
open CNF Label OriginalFile NativeNetwork Locations PermissionSchedule
open scoped Classical BigOperators
variable {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
variable (simple:∀e:H,e.val.1≠e.val.2) {nw ne:ℕ} (vertices:W≃Fin nw) (edges:H≃Fin ne)
variable (σ:Vertex W→Bool) (large:4≤appendixDepth (inputSize (graph H reg)))
theorem completed_original:
    let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple
    let vi:=vertexIds vertices;let ei:=edgeIds H reg simple vertices edges
    let v:=restored10 gr key deg vi ei edges large (payload gr key deg vi ei edges σ large)
    v=σ ∧ contraction (CNF.network gr deg ℤ σ)=((edgePass innerEdges v && edgePass (outerEdges H reg) v).toNat:ℤ) ∧
    Fintype.card (Request gr key deg vi ei edges σ)=Fintype.card (Vertex W)*(10*M gr+1) ∧
    jointOps gr key deg vi ei edges σ≤Fintype.card (Vertex W)*(2*ticketCap (M gr)+3):=by
  let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple
  let vi:=vertexIds vertices;let ei:=edgeIds H reg simple vertices edges
  have truth:=completedSigns gr key deg vi ei edges σ large (perfect H reg)
  refine ⟨truth,?_,register_count gr key deg vi ei edges σ,all_orders gr key deg vi ei edges σ large (perfect H reg)⟩
  dsimp only;rw [truth];exact counted H reg simple σ
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.OriginalFile.linear_lower
#print axioms Paper7.FourCloneMoment.Triangles.completed_original
