import Paper7.WordMultiTapeGeneralRows

/-! The general tableau also accepts a concrete raw finite-track
configuration. Zero initial heads suffice for its entire visible window;
the initial formulas must still prove every real cell and register. -/
namespace Paper7.WordSimulation.MultiTape.GeneralTableau
open BooleanTree CounterCode.Stmt.Emitter Interpreter UniformTableau

theorem raw_visible (M : Machine q k B) (S : Config q k B) (zero : S.head=fun _=>0)
    (L t T : ℕ) (past : t≤T) : Visible (-(T:ℤ)) (windowSize L T) (MultiTape.run M S t):=by
  intro j
  have bound:=reach M S t j
  rw [zero] at bound
  change 0-(t:ℤ)≤(MultiTape.run M S t).head j ∧ (MultiTape.run M S t).head j≤0+(t:ℤ) at bound
  let z:=(MultiTape.run M S t).head j+(T:ℤ)
  have nonnegative : 0≤z:=by dsimp [z];omega
  have upper : z<(windowSize L T:ℕ):=by dsimp [z,windowSize];omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change (MultiTape.run M S t).head j= -(T:ℤ)+(z.toNat:ℤ)
  rw [Int.toNat_of_nonneg nonnegative]
  dsimp [z]
  omega

theorem checked_config (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (S : Config q k B) (zero : S.head=fun _=>0) (bits : Fin (n.eval v)→Bool)
    (initialCorrect : ∀a∈(columns q k B n (window L T) regs cells).tasks v,
      correctAt (model M S (-(T.eval v:ℤ)) bits ((window L T).eval v)) a) :
    ∀a∈(source M n L T regs cells).tasks v,
      correctAt (model M S (-(T.eval v:ℤ)) bits ((window L T).eval v)) a:=by
  let W:=window L T
  intro a h
  rcases List.mem_append.mp h with start_|rec
  · exact initialCorrect a start_
  · obtain ⟨j,mem,once⟩:=List.mem_flatMap.mp rec
    have past : j≤T.eval v:=(List.mem_range.mp mem).le
    have vis : Visible (-(T.eval v:ℤ)) (W.eval v) (MultiTape.run M S j):=by
      rw [window_value]
      exact raw_visible M S zero (L.eval v) j (T.eval v) past
    exact slice_correct M S bits _ j (W.eval v) n.up (.var (Fin.last d)) W.up (extend v j)
      (Term.lifted ..) (by simp [Term.eval,extend]) (Term.lifted ..) vis a once

theorem execute_config (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (S : Config q k B) (zero : S.head=fun _=>0) (bits : Fin (n.eval v)→Bool)
    (initialCorrect : ∀a∈(columns q k B n (window L T) regs cells).tasks v,
      correctAt (model M S (-(T.eval v:ℤ)) bits ((window L T).eval v)) a)
    (m : ℤ→Bool) (inputs : ∀i : Fin (n.eval v),m i.val=bits i) :
    ∀c : Col q k B ((window L T).eval v),
      rows 0 m ((program M n L T regs cells).rows v)
        (loc (rowBase (n.eval v) (T.eval v) q k B ((window L T).eval v)) ((window L T).eval v) c)=
      pin (-(T.eval v:ℤ)) (MultiTape.run M S (T.eval v)) c:=by
  let w:=(window L T).eval v
  let s:=source M n L T regs cells
  let t:=scratch q k B n L T
  let ref_:=model M S (-(T.eval v:ℤ)) bits w
  have ok:=checked_config M n L T regs cells v S zero bits initialCorrect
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

#print axioms execute_config
end Paper7.WordSimulation.MultiTape.GeneralTableau
