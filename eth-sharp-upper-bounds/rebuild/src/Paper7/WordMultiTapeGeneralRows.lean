import Paper7.WordMultiTapeGeneralProgram
import Paper7.WordMultiTapeFormulaFreshMemory

/-! Execute the complete general-track tableau as actual Boolean rows.
The uninitialized work interval can contain arbitrary previous data. -/
namespace Paper7.WordSimulation.MultiTape.GeneralTableau
open BooleanTree CounterCode.Stmt.Emitter Interpreter UniformTableau

theorem executed (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (seed : Start (n.eval v) (L.eval v) q k B) (bits : Fin (n.eval v)→Bool)
    (initialCorrect : ∀a∈(columns q k B n (window L T) regs cells).tasks v,
      correctAt (model M (initial seed bits) (-(T.eval v:ℤ)) bits ((window L T).eval v)) a)
    (m : ℤ→Bool) (inputs : ∀i : Fin (n.eval v),m i.val=bits i) :
    ∀c : Col q k B ((window L T).eval v),
      rows 0 m ((program M n L T regs cells).rows v)
        (loc (rowBase (n.eval v) (T.eval v) q k B ((window L T).eval v)) ((window L T).eval v) c)=
      pin (-(T.eval v:ℤ)) (MultiTape.run M (initial seed bits) (T.eval v)) c:=by
  let S:=initial seed bits
  let w:=(window L T).eval v
  let s:=source M n L T regs cells
  let t:=scratch q k B n L T
  let ref_:=model M S (-(T.eval v:ℤ)) bits w
  have ok:=source_checked M n L T regs cells v seed bits initialCorrect
  have length:=ends_at M n L T regs cells v
  have order : (s.tasks v).map Assignment.dst=List.range' (n.eval v) (s.tasks v).length:=by
    rw [all_length]
    exact all_ranges ..
  have data : agree (n.eval v) m ref_:=by
    intro i hi
    exact (inputs ⟨i,hi⟩).trans (indexed M S _ bits w (.inl ⟨i,hi⟩)).symm
  have real:=fresh_memory s v t m ref_ (n.eval v) order
    (fun a h=>(ok a h).1) (fun a h=>(ok a h).2) data length.le
  intro c
  let addr:=loc (rowBase (n.eval v) (T.eval v) q k B w) w c
  have bound : addr<t.eval v:=by
    simp only [t,scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt ..
  exact (real addr (bound.trans_eq length.symm)).trans (col_model M S _ bits w (T.eval v) c)

#print axioms executed
end Paper7.WordSimulation.MultiTape.GeneralTableau
