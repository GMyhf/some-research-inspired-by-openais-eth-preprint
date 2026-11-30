import Paper7.NormalBarrierSparseWalshCITapeOriginal
import Paper7.NormalBarrierSparseWalshCIQuotient

/-! The coefficient list on the ordinary output port itself supplies the
row basis and truth table for the minimum quotient. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.PhysicalQuotient
open QuadraticVerifier TraceSlices QuotientRecovery BinaryBasis LinearMap CircuitEncoding FrequencyQuotient
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open scoped BigOperators Classical
set_option maxHeartbeats 1100000

def Minimum (C:X w→Bool) (xs:List (X w×ℤ)) (s:ℕ):Prop:=
  let out_:=packedOutput C xs
  Function.Surjective (outputMap out_) ∧ ker (outputMap out_)=periods C ∧ out_.rank=dimension C ∧
  (∀x,outputBit out_ x=C x) ∧ (buildWork (rowList xs)).2≤s*(w*(1+3*w)+w)
theorem from_returned (C:X w→Bool) (xs:List (X w×ℤ)) (s:ℕ) (len:xs.length≤s)
    (vals:∀u z,(u,z)∈xs↔walsh C u≠0 ∧ z=walsh C u):Minimum C xs s:=by
  let rs:=basis_ xs
  have ord : Ordered rs:=by change Ordered (buildWork (rowList xs)).1;rw [(buildWork_exact _).1];exact build_ordered _
  have onto:=matrix_onto rs ord
  have ker_:=ker_from_list C xs vals
  have rank:rs.length=dimension C := by
    have eq:=(matrix rs).finrank_range_add_finrank_ker
    have whole:=(periods C).finrank_quotient_add_finrank (R:=F)
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,ker_] at eq
    unfold dimension;omega
  refine ⟨map_exact C xs ▸ onto,map_exact C xs ▸ ker_,rank,?_,?_⟩
  · intro x
    rw [print_bit]
    let y:=section_ rs (matrix rs x)
    have eq:matrix rs y=matrix rs x:=section_exact rs ord _
    have per:y-x∈periods C:=ker_ ▸ mem_ker.mpr ((map_sub _ ..).trans (sub_eq_zero.mpr eq))
    exact bit_eq ((quotient_kernel C y x).mpr per)
  · exact (buildWork_exact _).2.trans (Nat.mul_le_mul_right _ (by simpa only [rowList,List.length_map] using len))

theorem original (α:ℝ) (pos:0<α):∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃K:ℝ,0<K ∧ ∃e:ℕ,
    ∀(w:ℕ) (c:Circuit (Fin w)) (s:ℕ),0<s→(TraceSlices.spectrum (predicate c)).card≤s→
    ∃xs:List (X w×ℤ),(xs.map Prod.fst).Nodup ∧ xs.length≤s ∧
      (∀u z,(u,z)∈xs↔walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u) ∧ Minimum (predicate c) xs s ∧
      ∃T:ℕ,(T:ℝ)≤K*(s:ℝ)^(1+α)*(Work.sourceSize w c.gates:ℝ)^e ∧
        FileCall.Returns D o (Fields.word (PhysicalTape.source c s)) (Fields.word (PhysicalTape.output w (accepted c.eval) xs)) T T:=by
  obtain ⟨D,o,K,kp,e,go⟩:=PhysicalTape.original α pos
  refine ⟨D,o,K,kp,e,?_⟩;intro w c s sp cap
  obtain ⟨xs,un,sz,vals,_,_,r⟩:=go w c s sp cap
  exact ⟨xs,un,sz,vals,from_returned _ _ s sz vals,r⟩
end Paper7.NormalBarrier.SparseWalshCI.PhysicalQuotient
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalQuotient.original
