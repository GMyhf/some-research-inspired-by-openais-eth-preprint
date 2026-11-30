import T2TannerBasisOuterRate
import T2TannerBasisInnerLength02
import ClauseTannerSourceUniformRate

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

/-- One actual complete ranked graph search, with measured resource
majorants taken from a single same-size reference candidate. The reference
rank is not passed to the machine. -/
theorem actual_graph_complete_rate (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ R : ActualTannerInnerBudget,
      ∃ A a L b X x C e K h Y y : Nat, ∀ s : TannerLeaf,
      let source := canonicalGraphSearch k
      let ref : Fin (source.limit s) := ⟨0,Nat.two_pow_pos _⟩
      let q := canonicalGraphPoint k s ref
      let inner := q.graphInner
      let prep := A*(q.input.length+1)^a
      let T := prep+1+R.clock inner.packed.state inner.raw+1+L*2^b
      let W := max (max prep (R.space inner.packed.state inner.raw)) (L*2^b)
      let setup := X*((source.src s).length+1)^x
      let states := fun j=>(source.state s j).encode
      let sigma := 6*source.rw s+4+(source.dataFields s).2.length+4
      let fixed := K*((states 0).length+(states (source.limit s)).length+1)^h
      let retire := Y*((source.endBank s).encode.length+1)^y
      let each := C*(sigma+4)^e
      ∃ u ≤ setup+1+fixed+source.limit s*(116*(sigma+1)+28*(each+T))+1+retire,
        FileCall.Returns Z o (Fields.word (source.src s)) (Fields.word (source.finalRank s).out) u
          (max (max setup (max fixed (116*(sigma+1)+16*(each+W)))) retire) := by
  obtain ⟨D,d,R,A,a,L,b,run⟩ := actual_graph_outer_rate k
  obtain ⟨Z,o,X,x,C,e,K,h,Y,y,attach⟩ :=
    actual_source_uniform_rate (canonicalGraphSearch k) D d
  refine ⟨Z,o,R,A,a,L,b,X,x,C,e,K,h,Y,y,?_⟩
  intro s source ref q inner prep T W
  apply attach s T W
  intro j
  let v := canonicalGraphPoint k s j
  have input_eq : v.input.length = q.input.length := by
    change (canonicalGraphPoint k s j).input.length =
      (canonicalGraphPoint k s ref).input.length
    rw [canonical_graph_request,canonical_graph_request]
    change (render _ _ _ _ _ _ _).request.length=(render _ _ _ _ _ _ _).request.length
    rw [rank_request_length,rank_request_length]
  have width_eq : v.graphInner.packed.state.rw=inner.packed.state.rw := rfl
  have limit_eq : v.graphInner.packed.state.limit=inner.packed.state.limit := rfl
  have body_eq : v.graphInner.packed.state.body.length=inner.packed.state.body.length :=
    (canonical_graph_inner_body_length k s j).trans (canonical_graph_inner_body_length k s ref).symm
  have raw_eq : v.graphInner.raw.length=inner.raw.length :=
    (canonical_graph_inner_raw_length k s j).trans (canonical_graph_inner_raw_length k s ref).symm
  have rclock : R.clock v.graphInner.packed.state v.graphInner.raw =
      R.clock inner.packed.state inner.raw := by
    simp only [ActualTannerInnerBudget.clock,ActualTannerInnerBudget.pointTime,
      actualInnerWidth,width_eq,limit_eq,body_eq,raw_eq]
  have rspace : R.space v.graphInner.packed.state v.graphInner.raw =
      R.space inner.packed.state inner.raw := by
    simp only [ActualTannerInnerBudget.space,ActualTannerInnerBudget.pointTime,
      actualInnerWidth,width_eq,body_eq,raw_eq]
  obtain ⟨u,hu,out⟩ := run v
  change u ≤ A*(v.input.length+1)^a+1+R.clock v.graphInner.packed.state v.graphInner.raw+1+L*2^b at hu
  rw [input_eq,rclock] at hu
  change FileCall.Returns D d (Fields.word v.input)
    (Fields.word (mask 2 (acceptScore
      (goodStream v.rowWidth v.rowCount v.threshold) v.n))) u
    (max (max (A*(v.input.length+1)^a) (R.space v.graphInner.packed.state v.graphInner.raw)) (L*2^b)) at out
  rw [input_eq,rspace] at out
  exact ⟨u,hu,out⟩

#print axioms actual_graph_complete_rate
/-- One actual complete ranked local search, with measured resource
majorants taken from a single same-size reference candidate. The reference
rank is not passed to the machine. -/
theorem actual_local_complete_rate (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ R : ActualTannerInnerBudget,
      ∃ A a L b X x C e K h Y y : Nat, ∀ s : TannerLeaf,
      let source := canonicalLocalSearch k
      let ref : Fin (source.limit s) := ⟨0,Nat.two_pow_pos _⟩
      let q := canonicalLocalPoint k s ref
      let inner := q.localInner
      let prep := A*(q.input.length+1)^a
      let T := prep+1+R.clock inner.packed.state inner.raw+1+L*2^b
      let W := max (max prep (R.space inner.packed.state inner.raw)) (L*2^b)
      let setup := X*((source.src s).length+1)^x
      let states := fun j=>(source.state s j).encode
      let sigma := 6*source.rw s+4+(source.dataFields s).2.length+4
      let fixed := K*((states 0).length+(states (source.limit s)).length+1)^h
      let retire := Y*((source.endBank s).encode.length+1)^y
      let each := C*(sigma+4)^e
      ∃ u ≤ setup+1+fixed+source.limit s*(116*(sigma+1)+28*(each+T))+1+retire,
        FileCall.Returns Z o (Fields.word (source.src s)) (Fields.word (source.finalRank s).out) u
          (max (max setup (max fixed (116*(sigma+1)+16*(each+W)))) retire) := by
  obtain ⟨D,d,R,A,a,L,b,run⟩ := actual_local_outer_rate k
  obtain ⟨Z,o,X,x,C,e,K,h,Y,y,attach⟩ :=
    actual_source_uniform_rate (canonicalLocalSearch k) D d
  refine ⟨Z,o,R,A,a,L,b,X,x,C,e,K,h,Y,y,?_⟩
  intro s source ref q inner prep T W
  apply attach s T W
  intro j
  let v := canonicalLocalPoint k s j
  have input_eq : v.input.length = q.input.length := by
    change (canonicalLocalPoint k s j).input.length =
      (canonicalLocalPoint k s ref).input.length
    rw [canonical_local_request,canonical_local_request]
    change (render _ _ _ _ _ _ _).request.length=(render _ _ _ _ _ _ _).request.length
    rw [rank_request_length,rank_request_length]
  have width_eq : v.localInner.packed.state.rw=inner.packed.state.rw := rfl
  have limit_eq : v.localInner.packed.state.limit=inner.packed.state.limit := rfl
  have body_eq : v.localInner.packed.state.body.length=inner.packed.state.body.length :=
    (canonical_local_inner_body_length k s j).trans (canonical_local_inner_body_length k s ref).symm
  have raw_eq : v.localInner.raw.length=inner.raw.length :=
    (canonical_local_inner_raw_length k s j).trans (canonical_local_inner_raw_length k s ref).symm
  have rclock : R.clock v.localInner.packed.state v.localInner.raw =
      R.clock inner.packed.state inner.raw := by
    simp only [ActualTannerInnerBudget.clock,ActualTannerInnerBudget.pointTime,
      actualInnerWidth,width_eq,limit_eq,body_eq,raw_eq]
  have rspace : R.space v.localInner.packed.state v.localInner.raw =
      R.space inner.packed.state inner.raw := by
    simp only [ActualTannerInnerBudget.space,ActualTannerInnerBudget.pointTime,
      actualInnerWidth,width_eq,body_eq,raw_eq]
  obtain ⟨u,hu,out⟩ := run v
  change u ≤ A*(v.input.length+1)^a+1+R.clock v.localInner.packed.state v.localInner.raw+1+L*2^b at hu
  rw [input_eq,rclock] at hu
  change FileCall.Returns D d (Fields.word v.input)
    (Fields.word (mask 2 (acceptScore
      (rankedGood v.rowCount v.rowWidth v.threshold) v.n))) u
    (max (max (A*(v.input.length+1)^a) (R.space v.localInner.packed.state v.localInner.raw)) (L*2^b)) at out
  rw [input_eq,rspace] at out
  exact ⟨u,hu,out⟩

#print axioms actual_local_complete_rate
end SharpETH.GeneralSender.ClauseBank


