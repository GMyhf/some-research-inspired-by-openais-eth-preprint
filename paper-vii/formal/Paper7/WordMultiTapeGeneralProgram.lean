import Paper7.WordMultiTapeGeneralSchedule

namespace Paper7.WordSimulation.MultiTape.GeneralTableau
open BooleanTree CounterCode.Stmt.Emitter Interpreter UniformTableau

theorem slice_correct (M : Machine q k B) (S : Config q k B) (x : Fin nn→Bool) (o : ℤ) (time width : ℕ)
    (n t W : Term d) (v : Fin d→ℕ) (nv : n.eval v=nn) (tv : t.eval v=time) (wv : W.eval v=width)
    (vis : Visible o width (MultiTape.run M S time)) :
    ∀a∈(clockRows M n t W).tasks v,correctAt (model M S o x width) a:=by
  subst nn;subst time;subst width
  let base:=baseTerm q k B n t W
  let next:=baseTerm q k B n (t.plus (.constant 1)) W
  have old : base.eval v=rowBase (n.eval v) (t.eval v) q k B (W.eval v):=base_value ..
  have later : next.eval v=rowBase (n.eval v) (t.eval v+1) q k B (W.eval v):=base_value ..
  intro a h
  rcases List.mem_append.mp h with c|step
  · exact checked_commands M S x o base W v (t.eval v) old vis a c
  · exact checked_next M S x o base next W v (t.eval v) old later vis a step

theorem source_checked (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (seed : Start (n.eval v) (L.eval v) q k B) (x : Fin (n.eval v)→Bool)
    (initialCorrect : ∀a∈(columns q k B n (window L T) regs cells).tasks v,
      correctAt (model M (initial seed x) (-(T.eval v:ℤ)) x ((window L T).eval v)) a) :
    ∀a∈(source M n L T regs cells).tasks v,
      correctAt (model M (initial seed x) (-(T.eval v:ℤ)) x ((window L T).eval v)) a:=by
  let W:=window L T
  let S:=initial seed x
  intro a h
  rcases List.mem_append.mp h with start_|rec
  · exact initialCorrect a start_
  · obtain ⟨j,mem,once⟩:=List.mem_flatMap.mp rec
    have past : j≤T.eval v:=(List.mem_range.mp mem).le
    have vis : Visible (-(T.eval v:ℤ)) (W.eval v) (MultiTape.run M S j):=by
      rw [window_value];exact window_visible M seed x j (T.eval v) past
    exact slice_correct M S x _ j (W.eval v) n.up (.var (Fin.last d)) W.up (extend v j)
      (Term.lifted ..) (by simp [Term.eval,extend]) (Term.lifted ..) vis a once

def program (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)):=
  (source M n L T regs cells).compile (scratch q k B n L T)
def memWidth (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)):=
  (scratch q k B n L T).plus (.constant (source M n L T regs cells).height)

theorem final_bits (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (seed : Start (n.eval v) (L.eval v) q k B) (bits : Fin (n.eval v)→Bool)
    (initialCorrect : ∀a∈(columns q k B n (window L T) regs cells).tasks v,
      correctAt (model M (initial seed bits) (-(T.eval v:ℤ)) bits ((window L T).eval v)) a) :
    let w:=(window L T).eval v
    let W:=(memWidth M n L T regs cells).eval v
    ∀c : Col q k B w, ∃i : Fin W,i.val=loc (rowBase (n.eval v) (T.eval v) q k B w) w c ∧
      (RelativeSSA.circuit W (RelativeSSA.layers W ((program M n L T regs cells).rows v))).run
        (fun j=>Flat.external bits j.val) i=pin (-(T.eval v:ℤ)) (MultiTape.run M (initial seed bits) (T.eval v)) c:=by
  let S:=initial seed bits
  let w:=(window L T).eval v
  let C:=source M n L T regs cells
  let t:=scratch q k B n L T
  let W:=(memWidth M n L T regs cells).eval v
  let m:=model M S (-(T.eval v:ℤ)) bits w
  have verified:=source_checked M n L T regs cells v seed bits initialCorrect
  have length:=ends_at M n L T regs cells v
  have order : (C.tasks v).map Assignment.dst=List.range' (n.eval v) (C.tasks v).length:=by
    rw [all_length];exact all_ranges ..
  have input_ : agree (n.eval v) (Flat.external bits) m:=by
    intro i h;let j : Fin (n.eval v):=⟨i,h⟩
    exact (Flat.external_at bits j).trans (indexed M S _ bits w (.inl j)).symm
  have full:=original_program C v t (Flat.external bits) m (n.eval v) order
    (fun a h=>(verified a h).1) (fun a h=>(verified a h).2) input_ length.le
  change ∀c : Col q k B w, ∃i : Fin W,i.val=loc (rowBase (n.eval v) (T.eval v) q k B w) w c ∧
    (RelativeSSA.circuit W (RelativeSSA.layers W ((program M n L T regs cells).rows v))).run
      (fun j=>Flat.external bits j.val) i=pin (-(T.eval v:ℤ)) (MultiTape.run M S (T.eval v)) c
  intro c
  let cell:=loc (rowBase (n.eval v) (T.eval v) q k B w) w c
  have before : cell<t.eval v:=by
    change cell<(scratch q k B n L T).eval v
    rw [scratch];simp only [Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt ..
  have room : cell<W:=before.trans_le (Nat.le_add_right ..)
  let i : Fin W:=⟨cell,room⟩
  exact ⟨i,rfl,(full.1 i (before.trans_eq length.symm)).trans (col_model M S _ bits w (T.eval v) c)⟩

#print axioms final_bits
end Paper7.WordSimulation.MultiTape.GeneralTableau
