import Paper7.CircuitLanguageExplicitLayout

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter ResidueVerdict

def Layout.map (f : α→β) (l : Layout α):Layout β:=⟨f l.rowWidth,f l.size,f l.pins,f l.tag,f l.inputs,f l.gates,f l.table,f l.out,f l.assignment⟩
theorem layout_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).map (Term.eval v)=layout (s.values v):=by
  simp only [Layout.map,terms,layout,positions,Shape.values,Shape.map,Term.times_value,Term.plus,Term.eval,Bin.eval,id_eq]

theorem rowWidth_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).rowWidth.eval v=(layout (s.values v)).rowWidth:=
  congrArg Layout.rowWidth (layout_value s v)
theorem size_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).size.eval v=(layout (s.values v)).size:=
  congrArg Layout.size (layout_value s v)
theorem pins_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).pins.eval v=(layout (s.values v)).pins:=
  congrArg Layout.pins (layout_value s v)
theorem tag_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).tag.eval v=(layout (s.values v)).tag:=
  congrArg Layout.tag (layout_value s v)
theorem inputs_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).inputs.eval v=(layout (s.values v)).inputs:=
  congrArg Layout.inputs (layout_value s v)
theorem gates_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).gates.eval v=(layout (s.values v)).gates:=
  congrArg Layout.gates (layout_value s v)
theorem table_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).table.eval v=(layout (s.values v)).table:=
  congrArg Layout.table (layout_value s v)
theorem out_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).out.eval v=(layout (s.values v)).out:=
  congrArg Layout.out (layout_value s v)
theorem assignment_value (s : Shape (Term k)) (v : Fin k→ℕ): (terms s).assignment.eval v=(layout (s.values v)).assignment:=
  congrArg Layout.assignment (layout_value s v)
end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.layout_value
