import Paper7.WordMultiTapeScatteredInput
import Paper7.WordMultiTapeGeneralConfig

namespace Paper7.WordSimulation.MultiTape.ScatteredInput
open BooleanTree CounterCode.Stmt.Emitter UniformTableau

theorem field_congr (f : Field ℕ) (N : ℕ) (bounded : f.valid N) (m raw : ℤ→Bool)
    (same : agree N m raw) (z : ℤ) : f.read m z=f.read raw z:=by
  unfold Field.read
  split
  next inside=>exact same _ (bounded _ (by omega))
  next outside=>rfl

theorem state_congr (control : Fin q→Bool) (fields : Fin k→Fin B→Option (Field ℕ))
    (N : ℕ) (bounded : ∀i h f,fields i h=some f→f.valid N)
    (m raw : ℤ→Bool) (same : agree N m raw) : state control fields m=state control fields raw:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_⟩
  funext i z h
  unfold media
  cases eq:fields i h with
  | none=>rfl
  | some f=>exact field_congr f N (bounded i h f eq) m raw same z

def lifted (fields : Fin k→Fin B→Option (Field (Term d))):=
  fun i h=>(fields i h).map Field.up

theorem field_lifted (f : Field (Term d)) (v : Fin d→ℕ) (j : ℕ) : f.up.values (extend v j)=f.values v:=by
  cases f
  simp only [Field.up,Field.values,Term.lifted]

theorem lifted_values (fields : Fin k→Fin B→Option (Field (Term d))) (v : Fin d→ℕ) (j : ℕ) :
    evaluated (lifted fields) (extend v j)=evaluated fields v:=by
  funext i h
  simp only [evaluated,lifted,Option.map_map,Function.comp_def,field_lifted]

def registers (control : Fin q→Bool) : Fin q→Formula d:=fun i=>.fixed (control i)
def cells (fields : Fin k→Fin B→Option (Field (Term d))) (T : Term d):=
  lane (lifted fields) T.up (.var (Fin.last d))

theorem checked_input (M : Machine q k B) (control : Fin q→Bool)
    (fields : Fin k→Fin B→Option (Field (Term d))) (n T : Term d) (v : Fin d→ℕ)
    (bounded : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (raw : ℤ→Bool) (bits : Fin (n.eval v)→Bool) (input : ∀i,raw i.val=bits i) :
    let S:=state control (evaluated fields v) raw
    ∀a∈(columns q k B n (window (.constant 0) T) (registers control) (cells fields T)).tasks v,
      correctAt (model M S (-(T.eval v:ℤ)) bits ((window (.constant 0) T).eval v)) a:=by
  let W:=window (.constant 0) T
  let S:=state control (evaluated fields v) raw
  let m:=model M S (-(T.eval v:ℤ)) bits (W.eval v)
  have source : agree (n.eval v) m raw:=by
    intro i hi
    exact (indexed M S _ bits (W.eval v) (.inl ⟨i,hi⟩)).trans (input ⟨i,hi⟩).symm
  have bounds : ∀i h f,evaluated fields v i h=some f→f.valid (n.eval v):=by
    intro i h f hit
    obtain ⟨g,original,rfl⟩:=Option.map_eq_some_iff.mp hit
    exact bounded i h g original
  have genuine : state control (evaluated fields v) m=S:=state_congr control _ _ bounds m raw source
  apply column_tasks
  · intro i
    have tar:=col_model M S (-(T.eval v:ℤ)) bits (W.eval v) 0 (.inl i)
    simp only [reg_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    exact ⟨trivial,tar.symm⟩
  · intro l i
    let ev:=extend v i.val
    have index : (Term.var (Fin.last d)).eval ev=i.val:=by simp [ev,Term.eval,extend]
    have value:=lane_value control (lifted fields) T.up (.var (Fin.last d)) ev m (W.eval v) i index l
    rw [show ev=extend v i.val from rfl,lifted_values,Term.lifted,genuine] at value
    have limits : ∀j h f,lifted fields j h=some f→(f.values ev).valid (n.eval v):=by
      intro j h f hit
      obtain ⟨g,old,rfl⟩:=Option.map_eq_some_iff.mp hit
      rw [show ev=extend v i.val from rfl,field_lifted]
      exact bounded j h g old
    have safe:=lane_safe (lifted fields) T.up (.var (Fin.last d)) ev (n.eval v) limits l
    have tar:=col_model M S (-(T.eval v:ℤ)) bits (W.eval v) 0 (.inr (l,i))
    simp only [lane_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    have low : n.eval v≤laneLoc q (n.eval v) (W.eval v) l i.val:=Nat.le_add_right ..
    exact ⟨Expr.increase _ low safe,value.trans tar.symm⟩

#print axioms checked_input
end Paper7.WordSimulation.MultiTape.ScatteredInput
