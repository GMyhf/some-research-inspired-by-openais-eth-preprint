import Paper7.FourCloneMomentRationalModes
import Paper7.FourCloneMomentCompleted
import Paper7.FinitePrecisionMenuParity

/-! Polynomial agreement of the whole completed register, including
every old tensor, every native row allocation, and the outer product
over all child groups. No per-probe answer is assumed in this proof. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbePolynomials
open FinitePrecision NativeCauchy TruncatedProbeMenu NativePackets NativeTiles FiniteTiles ModeLabels
  NativeNetwork SelectedRows SelectedPacket NativePacketSum
open scoped Classical BigOperators Polynomial
variable {R:Type} [CommRing R]
theorem allSum {I:Type} [Fintype I] (f:I→R→R) (each:∀i,Shape (f i)):Shape (fun z=>∑i,f i z):=
  sum _ _ (fun i _=>each i)
theorem allProd {I:Type} [Fintype I] (f:I→R→R) (each:∀i,Shape (f i)):Shape (fun z=>∏i,f i z):=
  prod _ _ (fun i _=>each i)
variable {a B d r n:ℕ} {P:Layout a B} (L:TileMap P d r) (s:Symbols B r)
  (small:d<a) (t:Word (a+1)) (pr:Printed L s) (active:Active d t)
  (φ:Base→+*R) (p:ℕ) (nil:(2:R)^p=0)
theorem local_shape (k:Fin B) (g:Fin r) (i:Fin (L.rows k g)) (x:Cols L k g→Bool):
    Shape (fun z:R=>localVal L s t z k g i x):=by
  unfold localVal;apply allSum;intro u;by_cases belongs:src s k u=g
  · simp only [if_pos belongs];unfold tileValue;apply allSum;intro j
    exact mul ⟨kernel _ _ _,fun z=>kernel_at _ _ _ z⟩ (constant _)
  · simp only [if_neg belongs];exact constant 0
include pr active φ nil in
theorem target (k:Fin B) (g:Fin r) (i:Fin (L.rows k g)) (v:Target s k g d n):
    Shape (fun z:R=>targetCoeff L s small t z k g i v):=by
  have no:=address_cross L s pr small t active k g i _ v.1.property.1
  have ne:t≠anchor L small k g i v.1.val:=by intro eq_;apply no;rw [eq_];simp [gap]
  exact mode_shape φ p nil _ t _ ne _ _
include pr active φ nil in
theorem packet (β:Address s d n) (k:Fin B) (g:Fin r) (x:PBits L k g):
    Shape (fun z:R=>entry L s small t z β k g x):=by
  classical
  simp_rw [←computed_entry];unfold computed
  apply mul _ (constant _);unfold ModeChoices.coefficient;apply sum _ _;intro pick _
  by_cases selected:ModeChoices.degreeOf pick=β k g
  · simp only [if_pos selected];apply allProd;intro i
    cases v:pick i with
    | none=>
      change Shape (fun z:R=>if x.1 i then localVal L s t z k g i x.2 else 1-localVal L s t z k g i x.2)
      cases h:x.1 i
      · simp only [Bool.false_eq_true,if_false];exact sub (constant 1) (local_shape L s t k g i x.2)
      · simp only [if_true];exact local_shape L s t k g i x.2
    | some w=>
      change Shape (fun z:R=>if x.1 i then targetCoeff L s small t z k g i w else -targetCoeff L s small t z k g i w)
      have shaped:=target L s small t pr active φ p nil k g i w
      cases h:x.1 i
      · simp only [Bool.false_eq_true,if_false];simpa only [zero_sub] using sub (constant 0) shaped
      · simp only [if_true];exact shaped
  · simp only [if_neg selected];exact constant 0
variable {N:Net R} (F:Packing N a B) (O:Ownership F d r)
include φ nil in
theorem whole (record:Printed O.tiles s) (active_:Active d t) (β:Address s d n):
    ∃Q:R[X],Q.natDegree≤p ∧ ∀z:R,Q.eval z=∏g,contraction (SelectedRecurrence.childNet s small t z F O β g):=by
  apply actual_degree _ p nil;apply allProd;intro g;simp_rw [SelectedRecurrence.child_value];unfold value
  apply allSum;intro x;apply mul (constant _);apply allProd;intro k
  exact packet O.tiles s small t record active_ φ p nil β k g _
end Paper7.FourCloneMoment.ProbePolynomials
#print axioms Paper7.FourCloneMoment.ProbePolynomials.whole
