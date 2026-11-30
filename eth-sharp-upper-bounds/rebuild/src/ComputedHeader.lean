import NativeProducerAssembly

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open NativeDfsControl.Files NativeDfsActive.History

/-- An exact CP74 unary tuple from physically computed metadata.
Metadata need not be Prints (e.g. it may be produced by controller loops). -/
theorem tuple_computes {I : Type} (src : I → Word) (k : Nat) (v : I → Fin k → Nat)
    (fields : ∀ j, Computes src (fun i=>tally (v i j))) :
    Computes src (fun i=>tuple (v i)) := by
  induction k with
  | zero => exact (constant src []).computes
  | succ k ih =>
    exact (fields 0).both (ih (fun i j=>v i j.succ) (fun j=>fields j.succ))

/-- Real ordinary finishing stage with the exact bare-incidence Raw.Input
framing. Requires two genuine computed banks and five computed fields, not
merely denotational functions or a lookup-cost hypothesis. -/
theorem native_complete_from_computes {I : Type} (source : I → Word) (job : I → Raw.Input)
    (field : ∀ j : Fin 5, Computes source (fun i=>tally ((job i).numbers j)))
    (edgeBank : Computes source (fun i=>(job i).g.graph.raw))
    (desc : Computes source (fun i=>(job i).g.descriptor)) :
    Computes source (fun i=>(job i).source) :=
  (tuple_computes source 5 (fun i=>(job i).numbers) field).both (edgeBank.both desc)

#print axioms tuple_computes
#print axioms native_complete_from_computes
end
end SharpETH.Fixed.Producer
