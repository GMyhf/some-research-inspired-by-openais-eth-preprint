import Paper7.WordMultiTapeTableauSchedule
import Paper7.WordMultiTapeFlatExecution

/-! End-to-end source correctness. The quantified reference memory is
used only for the proof. The actual shared circuit receives the
original literal input bits and reproduces every final state pin. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open BooleanTree CounterCode.Stmt.Emitter Interpreter

theorem slice_correct (M : Machine q k 2) (S : Config q k 2) (x : Fin nn→Bool) (o : ℤ) (time width : ℕ)
    (n t W : Term d) (v : Fin d→ℕ) (nv : n.eval v=nn) (tv : t.eval v=time) (wv : W.eval v=width)
    (vis : Visible o width (MultiTape.run M S time)) :
    ∀a∈(clockRows M n t W).tasks v,correctAt (model M S o x width) a:=by
  subst nn;subst time;subst width
  let base:=baseTerm q k 2 n t W
  let next:=baseTerm q k 2 n (t.plus (.constant 1)) W
  have old : base.eval v=rowBase (n.eval v) (t.eval v) q k 2 (W.eval v):=base_value ..
  have later : next.eval v=rowBase (n.eval v) (t.eval v+1) q k 2 (W.eval v):=base_value ..
  intro a h
  rcases List.mem_append.mp h with c|step
  · exact checked_commands M S x o base W v (t.eval v) old vis a c
  · exact checked_next M S x o base next W v (t.eval v) old later vis a step

theorem source_checked (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) (v : Fin d→ℕ) (x : Fin (n.eval v)→Bool) :
    let S:=initial (binaryStart ctrl k (n.eval v)) x
    let W:=(window n T).eval v
    ∀a∈(source M ctrl n T).tasks v,correctAt (model M S (-(T.eval v:ℤ)) x W) a:=by
  let W:=window n T
  let S:=initial (binaryStart ctrl k (n.eval v)) x
  change ∀a∈(source M ctrl n T).tasks v,correctAt (model M S (-(T.eval v:ℤ)) x (W.eval v)) a
  intro a h
  rcases List.mem_append.mp h with start_|rec
  · exact checked_input M ctrl n T W v x a start_
  · obtain ⟨j,mem,once⟩:=List.mem_flatMap.mp rec
    have past : j≤T.eval v:=(List.mem_range.mp mem).le
    have vis : Visible (-(T.eval v:ℤ)) (W.eval v) (MultiTape.run M S j):=by
      rw [window_value];exact window_visible M (binaryStart ctrl k (n.eval v)) x j (T.eval v) past
    exact slice_correct M S x _ j (W.eval v) n.up (.var (Fin.last d)) W.up (extend v j)
      (Term.lifted ..) (by simp [Term.eval,extend]) (Term.lifted ..) vis a once

def program (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d):=(source M ctrl n T).compile (scratch q k n T)
def memWidth (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d):=(scratch q k n T).plus (.constant (source M ctrl n T).height)

theorem final_bits (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) (v : Fin d→ℕ) (bits : Fin (n.eval v)→Bool) :
    let w:=(window n T).eval v
    let W:=(memWidth M ctrl n T).eval v
    let gs:=RelativeSSA.layers W ((program M ctrl n T).rows v)
    let C:=MultiTape.run M (initial (binaryStart ctrl k (n.eval v)) bits) (T.eval v)
    ∀c : Col q k 2 w, ∃i : Fin W,i.val=loc (rowBase (n.eval v) (T.eval v) q k 2 w) w c ∧
      (RelativeSSA.circuit W gs).run (fun j=>Flat.external bits j.val) i=pin (-(T.eval v:ℤ)) C c:=by
  let S:=initial (binaryStart ctrl k (n.eval v)) bits
  let w:=(window n T).eval v
  let C:=source M ctrl n T
  let t:=scratch q k n T
  let W:=(memWidth M ctrl n T).eval v
  let m:=model M S (-(T.eval v:ℤ)) bits w
  have verified:=source_checked M ctrl n T v bits
  have length:=ends_at M ctrl n T v
  have order : (C.tasks v).map Assignment.dst=List.range' (n.eval v) (C.tasks v).length:=by rw [all_length];exact all_ranges ..
  have input_ : agree (n.eval v) (Flat.external bits) m:=by
    intro i h;let j : Fin (n.eval v):=⟨i,h⟩
    exact (Flat.external_at bits j).trans (indexed M S _ bits w (.inl j)).symm
  have full:=original_program C v t (Flat.external bits) m (n.eval v) order
    (fun a h=>(verified a h).1) (fun a h=>(verified a h).2) input_ length.le
  change ∀c : Col q k 2 w, ∃i : Fin W,i.val=loc (rowBase (n.eval v) (T.eval v) q k 2 w) w c ∧
    (RelativeSSA.circuit W (RelativeSSA.layers W ((program M ctrl n T).rows v))).run (fun j=>Flat.external bits j.val) i=
      pin (-(T.eval v:ℤ)) (MultiTape.run M S (T.eval v)) c
  intro c
  let cell:=loc (rowBase (n.eval v) (T.eval v) q k 2 w) w c
  have before : cell<t.eval v:=by
    change cell<(scratch q k n T).eval v
    rw [scratch];simp only [Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt .. 
  have room : cell<W:=before.trans_le (Nat.le_add_right ..)
  let i : Fin W:=⟨cell,room⟩
  exact ⟨i,rfl,(full.1 i (before.trans_eq length.symm)).trans (col_model M S _ bits w (T.eval v) c)⟩

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.final_bits
