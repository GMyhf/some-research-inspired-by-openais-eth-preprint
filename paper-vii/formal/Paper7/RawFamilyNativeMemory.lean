import Paper7.RawFamilyExecution
import Paper7.NativeBinaryMemory

namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open DNNF.OrdinaryTree.SparseOrder.SourceTape

theorem native_memory (xs : List Bool):input xs=NativeBinary.memory xs:=by
  funext z
  by_cases h:0≤z ∧ z.toNat<xs.length
  · simp [input,Flat.external,h,NativeBinary.memory,Streaming.sym,not_lt.mpr h.1]
  · have clear:NativeBinary.memory xs z=false:=by
      apply NativeBinary.memory_blank
      omega
    simp only [input,Flat.external,dif_neg h,clear]

#print axioms native_memory
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
