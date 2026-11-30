import Paper7.RationalChargedCompiler
import Paper7.RationalSpecialization
import Paper7.ScalarExtensionCompilation

/-! The determining-domain and homogeneous-component conclusions with
the original number of binary operations, and genuinely free leaves. -/
namespace Paper7.RationalCharged
open MvPolynomial
variable {I:Type} {F:Type*} [Field F]

theorem determining {T:Type*} [Fintype T]
    (D:Set (I→F)) (hD:TraceTransfer.Determining D)
    (allowed:T→Set (I→F)) (tr:T→Trace I F)
    (H:MvPolynomial I F) (d:ℕ) (hom:H.IsHomogeneous d)
    (cover:∀x∈D,∃t,x∈allowed t)
    (correct:∀t x,x∈D→x∈allowed t→(tr t).run x=some (eval x H)):
    ∃t,(∃x∈D,x∈allowed t) ∧ ∃Q:DivisionElimination.Output I F,
      Q.length≤36*(tr t).cost+22+5*(d+1).size ∧
        homogeneousComponent d (Q.body.formal.values X Q.port)=H:=by
  obtain ⟨t,realized,Q,bound,meaning⟩:=DivisionElimination.determining_component
    D hD allowed (fun t=>(tr t).compiled) H d hom cover
    (fun t x hx ha=>(tr t).compiled_run x _ (correct t x hx ha))
  refine ⟨t,realized,Q,?_,meaning⟩
  rw [Trace.compiled_cost] at bound
  omega

theorem original_cost {T:Type*} [Fintype T]
    (D:Set (I→F)) (hD:TraceTransfer.Determining D)
    (allowed:T→Set (I→F)) (tr:T→Trace I F)
    (H:MvPolynomial I F) (d L C:ℕ) (hom:H.IsHomogeneous d)
    (lower:RationalSpecialization.ComponentLowerBound H d L)
    (cover:∀x∈D,∃t,x∈allowed t)
    (correct:∀t x,x∈D→x∈allowed t→(tr t).run x=some (eval x H))
    (cost:∀t,(∃x∈D,x∈allowed t)→(tr t).cost≤C):
    L≤36*C+22+5*(d+1).size:=by
  obtain ⟨t,realized,Q,bound,meaning⟩:=determining D hD allowed tr H d hom cover correct
  have low:=lower Q meaning
  have high:=cost t realized
  omega

theorem formal_component [Infinite F] (t:Trace I F)
    (H:MvPolynomial I F) (d:ℕ) (hom:H.IsHomogeneous d)
    (formal:t.compiled.num=H*t.compiled.den) (nonzero:t.compiled.den≠0):
    ∃Q:DivisionElimination.Output I F,Q.length≤36*t.cost+22+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port)=H:=by
  obtain ⟨Q,bound,meaning⟩:=DivisionElimination.infinite_field_component t.compiled H d hom formal nonzero
  refine ⟨Q,?_,meaning⟩
  rw [Trace.compiled_cost] at bound
  omega

theorem finite_field_component (t:Trace I F)
    (H:MvPolynomial I F) (d:ℕ) (hom:H.IsHomogeneous d)
    (formal:t.compiled.num=H*t.compiled.den) (nonzero:t.compiled.den≠0):
    ∃Q:DivisionElimination.Output I (ScalarExtensionCompilation.InfiniteField F),
      Q.length≤36*t.cost+22+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port)=
        map ((algebraMap (Polynomial F) (ScalarExtensionCompilation.InfiniteField F)).comp Polynomial.C) H:=by
  obtain ⟨Q,bound,meaning⟩:=ScalarExtensionCompilation.concrete_extension_component t.compiled H d hom formal nonzero
  refine ⟨Q,?_,meaning⟩
  rw [Trace.compiled_cost] at bound
  omega

theorem specialized_cost {J:Type} {T:Type*} [Fintype T]
    (s:I→J⊕F) (a:F) (D:Set (J→F)) (hD:TraceTransfer.Determining D)
    (allowed:T→Set (J→F)) (tr:T→Trace I F)
    (H:MvPolynomial J F) (d L C:ℕ) (hom:H.IsHomogeneous d)
    (lower:RationalSpecialization.ComponentLowerBound H d L)
    (cover:∀x∈D,∃t,x∈allowed t)
    (correct:∀t x,x∈D→x∈allowed t→
      ∃y,(tr t).run (RationalSpecialization.substitute s x)=some y ∧ a*y=eval x H)
    (cost:∀t,(∃x∈D,x∈allowed t)→(tr t).cost≤C):
    L≤36*C+46+5*(d+1).size:=by
  have h:=RationalSpecialization.specialized_hybrid_cost s a D hD allowed
    (fun t=>(tr t).compiled) H d L (3*C+1) hom lower cover
    (by
      intro t x hx ha
      obtain ⟨y,run_,eq⟩:=correct t x hx ha
      exact ⟨y,(tr t).compiled_run _ _ run_,eq⟩)
    (by
      intro t ht
      rw [Trace.compiled_cost]
      have:=cost t ht
      omega)
  omega

end Paper7.RationalCharged
#print axioms Paper7.RationalCharged.original_cost
#print axioms Paper7.RationalCharged.formal_component
#print axioms Paper7.RationalCharged.finite_field_component
#print axioms Paper7.RationalCharged.specialized_cost
