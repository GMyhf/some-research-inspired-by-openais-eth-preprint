import Paper7.FinitePrecisionCreatedOracle

/-! A single outer threshold relation for each public prefix of
true child-network products and for the complete deformed probe. -/

namespace Paper7.NativeCount

open NativeNetwork NativeShadow NativePackets SelectedRows ModeLabels TruncatedProbeMenu Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {A I:Type} [CommRing A] [Algebra Base A] [Fintype I] (b:Module.Basis I Base A)

noncomputable def assignmentWeight (N:Net A) (x:N.E→Bool) : A :=
  (∏v,N.lval v x)*∏w,N.rval w x

variable {Q H:Type} [Fintype Q] [Fintype H] (N:Q→H→Net A)

abbrev Choices := (q:Q)×((g:H)→(N q g).E→Bool)

noncomputable def tupleWeight (w:Choices N) : A :=
  ∏g,assignmentWeight (N w.1 g) (w.2 g)

omit [Algebra Base A] in
theorem distribute_tuple :
    (∑q:Q,∏g:H,contraction (N q g))=∑w:Choices N,tupleWeight N w := by
  classical
  rw [Fintype.sum_sigma]
  apply sum_congr rfl;intro q _
  exact Fintype.prod_sum (fun g x=>assignmentWeight (N q g) x)

theorem prefix_paths (p:ℕ) (i:I) :
    coordinate b p i (NativeWords.reduce A p (∑q:Q,∏g:H,contraction (N q g)))=
      (Nat.card {w:Choices N × (Fin p→Bool) // FiniteThreshold.number w.2<
        (coordinate b p i (NativeWords.reduce A p (tupleWeight N w.1))).val}:FinitePrecision.Word p) := by
  rw [distribute_tuple N,map_sum];exact threshold_paths b p i _

variable {S R:Type} [CommRing S] [CommRing R] [Algebra ℚ R]
variable (D:Order S A R) {N₀:Net A} (G:Frozen S N₀)

/-- Any named public set of feasible source tuples and any initial
group list. The choices select independent raw child edge assignments. -/
theorem actual_prefix (p:ℕ) (t:G.Point) (j:G.Probe) (pool:Finset (G.Choice p t))
    (groups:Finset (Fin 64)) (i:I) :
    let W:pool→groups→Net A:=fun β g=>G.child D p t j β.val g.val
    let q:=G.index p t+1
    coordinate b q i (NativeWords.reduce A q (∑β:pool,∏g:groups,contraction (W β g)))=
      (Nat.card {w:Choices W × (Fin q→Bool) // FiniteThreshold.number w.2<
        (coordinate b q i (NativeWords.reduce A q (tupleWeight W w.1))).val}:FinitePrecision.Word q) :=
  prefix_paths b _ _ _

noncomputable def probeWeight (t:G.Point) (j:G.Probe) (u:Xbits G.F.P × Y G.F.P) : A :=
  leftValue G.F u.2*rightValue G.F u.1*
    ∏k,∏i,if u.2 k i then form G.F.P (weights G.F.P t.val (D.coeff (G.probes t j))) k (u.1 k) i
    else 1-form G.F.P (weights G.F.P t.val (D.coeff (G.probes t j))) k (u.1 k) i

/-- To compute a complete probe, guess just the original row/column
bits of the frame. The number of feasible modes need not be charged. -/
theorem actual_probe (p:ℕ) (t:G.Point) (j:G.Probe) (i:I) :
    let q:=G.index p t+1
    coordinate b q i (NativeWords.reduce A q
      (∑β:G.Choice p t,∏g,contraction (G.child D p t j β g)))=
      (Nat.card {w:(Xbits G.F.P × Y G.F.P) × (Fin q→Bool) // FiniteThreshold.number w.2<
        (coordinate b q i (NativeWords.reduce A q (probeWeight D G t j w.1))).val}:FinitePrecision.Word q) := by
  dsimp only
  rw [G.same_probe D,local_eval]
  have eq : deformation G.F.P (leftValue G.F) (rightValue G.F) (weights G.F.P t.val (D.coeff (G.probes t j)))=
      ∑w:Xbits G.F.P × Y G.F.P,probeWeight D G t j w :=
    (Fintype.sum_prod_type (probeWeight D G t j)).symm
  rw [eq,map_sum]
  exact threshold_paths b _ _ _

#print axioms actual_prefix
#print axioms actual_probe

end Paper7.NativeCount
