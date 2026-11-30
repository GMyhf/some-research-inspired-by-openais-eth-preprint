import Paper7.NativeArithmeticBooleanUniform

/-! Export the complete result to the first w cells of the physical
result tape. The output width is the original declared width. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Paper7.NativeBoolean.Evaluation
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
open NativeArithmeticFile

def resultCell (w n g : ℕ):=bank w n g+(count n g-1)*w

theorem result_disjoint (w n g : ℕ) : w≤resultCell w n g := by
  have positive : 1≤count n g-1:=by dsimp [count,base];omega
  have h:=Nat.mul_le_mul_right w positive
  dsimp [resultCell]
  nlinarith only [h]

@[irreducible] def exporter : Family 3:=
  let n:Term 3:=.var 0
  let w:Term 3:=.var 1
  let g:Term 3:=.var 2
  let b:=(Term.constant 18).times (n.plus (.constant 1))
  let q:=b.plus g
  let raw:=g.times (spanTerm w q)
  let bank:=raw.plus n
  let result:=bank.plus ((q.minus (.constant 1)).times w)
  .seq evaluator (copyTemplate w result (.constant 0))

theorem exporter_rows (v : Fin 3→ℕ) : exporter.rows v=
    program (v 1) (v 0) (v 2)++copyRows (v 1) (resultCell (v 1) (v 0) (v 2)) 0 := by
  rw [exporter,Family.rows,evaluator_rows,copy_template]
  simp only [Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,span_term,resultCell,base,count,raw,bank]

theorem exported (w n : ℕ) (ps : List Op) (x : Fin n→Bool) (valid : NativeBoolean.Valid (base n) ps) :
    view (Interpreter.rows 0 (memory (data w n ps x))
      (program w n ps.length++copyRows w (resultCell w n ps.length) 0)) 0 w=
      encode w (NativeBoolean.run ps (initial (R:=Word w) (inputPorts n) x) 0) := by
  rw [rows_append,copy_value w _ 0 _ (Or.inr (by simpa only [Nat.zero_add] using result_disjoint w n ps.length))]
  exact original_data w n ps x valid

theorem uniform_export :
    ∃C e : ℕ,∀(v : Fin 3→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∀(ps : List Op) (x : Fin (v 0)→Bool), ps.length=v 2 → NativeBoolean.Valid (base (v 0)) ps →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run exporter.machine (exporter.boot v (memory (data (v 1) (v 0) ps x))) t
      let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+exporter.recordPrinter.scratch)).slot 3) z 0
      view out 0 (v 1)=encode (v 1) (NativeBoolean.run ps (initial (R:=Word (v 1)) (inputPorts (v 0)) x) 0) ∧
      exporter.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=exporter.physical
  refine ⟨C,e,?_⟩
  intro v N bound ps x len valid
  have semantic:=exported (v 1) (v 0) ps x valid
  rw [len] at semantic
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound (memory (data (v 1) (v 0) ps x))
  rw [exporter_rows] at mem
  refine ⟨t,ht,?_,halt⟩
  rw [funext mem]
  exact semantic

#print axioms uniform_export
end Paper7.NativeBoolean.Evaluation
