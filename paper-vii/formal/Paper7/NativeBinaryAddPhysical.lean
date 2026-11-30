import Paper7.NativeBinaryAddTemplate
import Paper7.WordMultiTapeUniformFamily

/-! The width and all operand addresses are actual unary input data for
one fixed ordinary machine, independently of the numerical input words. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

@[irreducible] def addFamily (c : Bool) : Family 5:=addTemplate (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) c

theorem addition (c : Bool) :
    ∃C e : ℕ,∀(v : Fin 5→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∀(m : ℤ→Bool) (x y : ℕ),
      v 1+v 0≤v 3 → v 2+v 0≤v 3 → v 3+v 0≤v 4 →
      view m (v 1) (v 0)=BitStream.low (v 0) x [] →
      view m (v 2) (v 0)=BitStream.low (v 0) y [] →
      ∃t,t≤C*(N+1)^e ∧
      let F:=addFamily c
      let R:=run F.machine (F.boot v m) t
      let tape:=(RecordSource.Physical.Producer.rear (5+F.recordPrinter.scratch)).slot 3
      view (fun z=>R.tape tape z 0) (v 3) (v 0)=BitStream.low (v 0) (x+y+BitStream.digit c) [] ∧
      (∀j : ℕ,j<v 3 → R.tape tape j 0=m j) ∧ F.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=(addFamily c).physical
  refine ⟨C,e,?_⟩
  intro v N bound m x y ha hb hd ax by_
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound m
  have program : (addFamily c).rows v=addRows (v 0) (v 1) (v 2) (v 3) (v 4) c:=by
    rw [addFamily]
    exact add_template ..
  rw [program] at mem
  refine ⟨t,ht,?_,?_,halt⟩
  · rw [show (fun z=>(run (addFamily c).machine ((addFamily c).boot v m) t).tape
        ((RecordSource.Physical.Producer.rear (5+(addFamily c).recordPrinter.scratch)).slot 3) z 0)=
        rows 0 m (addRows (v 0) (v 1) (v 2) (v 3) (v 4) c) from funext mem]
    exact add_value _ _ _ _ _ _ _ _ _ ha hb hd ax by_
  · intro j hj
    exact (mem j).trans (add_old _ _ _ _ _ _ _ ha hb hd j hj)

#print axioms addition
end Paper7.NativeBinary
