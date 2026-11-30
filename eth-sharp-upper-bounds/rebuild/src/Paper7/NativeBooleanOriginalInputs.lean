import Paper7.NativeBooleanLiterals
import Paper7.WordMultiTapeUniformTableau

/-! The arithmetic circuit has exactly the source's original input
variables. The repeated initial slots are fixed fan-out wires, and
the source's zero anchor remains a public zero. -/

namespace Paper7.NativeBoolean

open WordSimulation WordSimulation.MultiTape

def inputPorts (n : ℕ) : List (Fin n):=List.ofFn (fun j=>j.rev)

theorem input_ports_length (n : ℕ) : (inputPorts n).length=n:=List.length_ofFn

theorem input_ports (n : ℕ) (x : Fin n→Bool) :
    RelativeSSA.peek ((inputPorts n).map x)=(RelativeSSA.inputs n).run x := by
  funext i
  by_cases h:i<n
  · have size : i<((inputPorts n).map x).length := by simpa only [List.length_map,input_ports_length] using h
    rw [RelativeSSA.peek,List.getElem?_eq_getElem size,Option.getD_some]
    simp only [inputPorts,List.getElem_map,List.getElem_ofFn,RelativeSSA.inputs,
      Block.run_project,Block.run_retain,dif_pos h,Sum.elim_inl]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · have size : ((inputPorts n).map x).length≤ i := by simp only [List.length_map,input_ports_length];omega
    rw [RelativeSSA.peek,List.getElem?_eq_none size,Option.getD_none]
    simp only [RelativeSSA.inputs,Block.run_project,dif_neg h,Block.run_retain,
      Sum.elim_inr,Block.run]

theorem raw_circuit_value {R : Type} [Ring R] (gs : List RelativeSSA.Gate) (n W : ℕ)
    (x : Fin n→Bool) (i : Fin W) :
    run (compile gs) (initial (R:=R) (inputPorts n) x) (18*(W-1-i.val))=
      bit ((RelativeSSA.rawCircuit n W gs).run x i) := by
  rw [literal_value]
  change bit (RelativeSSA.peek (RelativeSSA.eval gs ((inputPorts n).map x)) (W-1-i.val))=
    bit ((RelativeSSA.chain gs).run ((RelativeSSA.inputs n).run x) (W-1-i.val))
  rw [←input_ports,RelativeSSA.chain_value]

theorem original_final_bit {R : Type} [Ring R] (M : Machine q k 2) (ctrl : Fin q→Bool)
    (clock : CounterCode.Stmt.Emitter.Term 1) (n : ℕ) (x : Fin n→Bool)
    (c : UniformTableau.Col q k 2 (UniformTableau.Fixed.windowWidth clock n)) :
    run (compile (UniformTableau.Fixed.gates M ctrl clock n)) (initial (R:=R) (inputPorts n) x)
      (18*(UniformTableau.Fixed.space M ctrl clock n-1-UniformTableau.Fixed.addr clock n c))=
      bit (UniformTableau.pin (-(clock.eval (UniformTableau.Fixed.values n):ℤ))
        (WordSimulation.MultiTape.run M (WordSimulation.MultiTape.initial
          (UniformTableau.binaryStart ctrl k n) x) (clock.eval (UniformTableau.Fixed.values n))) c) := by
  have h:=raw_circuit_value (R:=R) (UniformTableau.Fixed.gates M ctrl clock n) n
    (UniformTableau.Fixed.space M ctrl clock n) x (UniformTableau.Fixed.port M ctrl clock n c)
  exact h.trans (congrArg bit (UniformTableau.Fixed.meaning M ctrl clock n x c))

#print axioms original_final_bit

end Paper7.NativeBoolean
