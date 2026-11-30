import Paper7.NativePublicBinaryField

namespace Paper7.NativeBinaryReverse
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  CircuitLanguages.Preparation

def code (n a b:Term k):Family k:=ResidueSlices.paint n b
  (.bit (a.up.plus ((n.up.minus (.constant 1)).minus (ResidueSlices.index k))))

theorem reversed (n a b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fit:a.eval v+n.eval v≤b.eval v):
    let out:=rows 0 m ((code n a b).rows v)
    view out (b.eval v) (n.eval v)=(view m (a.eval v) (n.eval v)).reverse ∧
      ∀j:ℕ,j<b.eval v→ out j=m j:=by
  have loc (j:ℕ):(a.up.plus ((n.up.minus (.constant 1)).minus (ResidueSlices.index k))).eval (extend v j)=
      a.eval v+(n.eval v-1-j):=by
    simp only [Term.plus,Term.minus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]
  obtain ⟨bits,old⟩:=ResidueSlices.painted n b
    (.bit (a.up.plus ((n.up.minus (.constant 1)).minus (ResidueSlices.index k)))) v m (by
      intro j hj
      change (a.up.plus ((n.up.minus (.constant 1)).minus (ResidueSlices.index k))).eval (extend v j)<b.eval v
      rw [loc];omega)
  refine ⟨?_,old⟩
  rw [view_ofFn,view_ofFn,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn
  funext i
  have hit:=bits i
  rw [UniformTableau.bit_value,loc] at hit
  simpa only [code,Fin.rev,Fin.val_mk,Nat.sub_sub,Nat.add_comm] using hit

end Paper7.NativeBinaryReverse
#print axioms Paper7.NativeBinaryReverse.reversed
