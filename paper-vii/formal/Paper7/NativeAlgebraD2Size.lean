import Paper7.NativeAlgebraD2Values
import Paper7.NativeDfsFileBounds

/-! Every public source byte and derived width is polynomial in the
original graph, relation, coefficient-height fields, and archive length.
No local evaluator's elapsed time is used as an encoding-size bound. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial.SourceGraph
open scoped BigOperators

theorem height_length {n:ℕ} (b:Fin n→ℕ):(Heights.fields b).length=n+∑i,b i:=by
  induction n with
  | zero=>simp [Heights.fields]
  | succ n ih=>
    rw [Heights.fields,List.length_append,List.length_cons,ih,Fin.sum_univ_succ]
    simp only [tally,List.length_replicate];omega

theorem parameter_bound (x:Given) (i:Fin 5):x.params i≤x.main:=by
  fin_cases i <;>dsimp [Given.params,Given.main,Given.count] <;>omega

theorem source_size:Small Given.main (fun x=>x.source.length):=by
  let basic:=Small.same Given.main
  have par (i:Fin 5):Small Given.main (fun x=>x.params i):=basic.of_le (fun x=>parameter_bound x i)
  have nv:Small Given.main Given.count:=basic.of_le (fun x=>by unfold Given.main;omega)
  have heights:Small Given.main (fun x=>∑i,x.bounds i):=basic.of_le (fun x=>by unfold Given.main;omega)
  have hs:Small Given.main (fun x=>(Heights.fields x.bounds).length):=by
    simp only [height_length];exact nv.add heights
  have ar:Small Given.main (fun x=>x.n+1):=basic.of_le (fun x=>by unfold Given.main;omega)
  have bits:Small Given.main (fun x=>x.fb+2):=(par 4).add (Small.const _ 2)
  have modulus:Small Given.main (fun x=>x.modFile.length):=by
    simp only [Given.modFile,NativeMonicHorner.coefficients_length]
    exact ar.mul bits
  have graph:Small Given.main (fun x=>x.g.raw.length):=basic.of_le (fun x=>by unfold Given.main;omega)
  have archive:Small Given.main (fun x=>x.archive.length):=basic.of_le (fun x=>by unfold Given.main;omega)
  exact (Small.tuple par).pair (hs.pair (modulus.pair (graph.pair archive)))

theorem request_size:Small Given.main (fun x=>x.request.length):=source_size.written prepared

theorem dimensions_small:
    Small Given.main Given.radix ∧ Small Given.main Given.length_ ∧
    Small Given.main Given.width ∧ Small Given.main Given.budget ∧
    Small Given.main Given.localBits ∧ Small Given.main (fun x=>NativeIntegerCRT.width x.budget):=by
  have got (f:Given→ℕ) (p:Prints Given.source (fun x=>tally (f x))):Small Given.main f:=by
    simpa only [tally,List.length_replicate] using source_size.written p
  exact ⟨got _ dimensions.1,got _ dimensions.2.1,got _ dimensions.2.2.1,
    got _ dimensions.2.2.2.1,got _ dimensions.2.2.2.2.1,got _ dimensions.2.2.2.2.2⟩

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.source_size
#print axioms Paper7.NativeAlgebraD2.dimensions_small
