import Paper7.NativeBivariateD2Values
import Paper7.NativeAlgebraD2Size

noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial.SourceGraph
open scoped BigOperators

theorem base_bound (x:Given):x.toGiven.main≤x.main:=by unfold Given.main;omega

theorem source_size:Small Given.main (fun x=>x.source.length):=by
  let basic:=Small.same Given.main
  have old:Small Given.main (fun x=>x.toGiven.main):=basic.of_le base_bound
  obtain ⟨A,e,bytes⟩:=NativeAlgebraD2.source_size
  have original:Small Given.main (fun x=>x.toGiven.source.length):=
    (old.polynomial A e).of_le (fun x=>bytes x.toGiven)
  have par (i:Fin 2):Small Given.main (fun x=>x.params i):=by
    apply basic.of_le
    intro x
    fin_cases i <;>dsimp [Given.params,Given.main] <;>omega
  exact original.pair (Small.tuple par)

theorem request_size:Small Given.main (fun x=>x.request.length):=source_size.written prepared

theorem dimensions_small:
    Small Given.main Given.radix ∧ Small Given.main Given.u ∧ Small Given.main Given.v ∧
    Small Given.main Given.length_ ∧ Small Given.main Given.budget ∧
    Small Given.main Given.localBits ∧ Small Given.main (fun x=>NativeIntegerCRT.width x.budget):=by
  have got (f:Given→ℕ) (p:Prints Given.source (fun x=>tally (f x))):Small Given.main f:=by
    simpa only [tally,List.length_replicate] using source_size.written p
  exact ⟨got _ dimensions.1,got _ dimensions.2.1,got _ dimensions.2.2.1,
    got _ dimensions.2.2.2.1,got _ dimensions.2.2.2.2.1,got _ dimensions.2.2.2.2.2.1,
    got _ dimensions.2.2.2.2.2.2⟩

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.source_size
#print axioms Paper7.NativeBivariateD2.dimensions_small
