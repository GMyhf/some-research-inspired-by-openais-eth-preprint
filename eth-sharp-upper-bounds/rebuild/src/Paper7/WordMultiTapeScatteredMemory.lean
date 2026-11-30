import Paper7.WordMultiTapeScatteredRows
import Paper7.WordMultiTapeComposition

/-! One execution of the scattered-input tableau retains its whole
source prefix and exposes every reachable terminal data location.
Downstream row programs use the terminal lanes without re-running the
simulated machine for each addressed cell. -/
namespace Paper7.WordSimulation.MultiTape.ScatteredInput
open BooleanTree CounterCode.Stmt.Emitter UniformTableau Interpreter

def footprint (q k B : ℕ) (n T : Term d):=GeneralTableau.scratch q k B n (.constant 0) T

theorem held (M : Machine q k B) (C : Config q k B) (t u : ℕ) (by_ : t≤u)
    (halt : M.table.get (MultiTape.code (read (run M C t)))=none) : run M C u=run M C t:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le by_
  rw [Sequential.run_add,Sequential.halted_run M (run M C t) halt]

theorem frame (M : Machine q k B) (control : Fin q→Bool) (fields : Fin k→Fin B→Option (Field (Term d)))
    (n T : Term d) (v : Fin d→ℕ) (bounded : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (raw old : ℤ→Bool) (input_ : agree (n.eval v) old raw) :
    let out:=rows 0 old ((program M control fields n T).rows v)
    agree (n.eval v) out old ∧ ∀(i : Fin k)(j : Fin B)(z : ℕ),z≤T.eval v→
      out (((resultCell q n T i j).eval v+z:ℕ):ℤ)=(run M (state control (evaluated fields v) raw) (T.eval v)).tape i z j:=by
  let W:=window (.constant 0) T
  let S:=state control (evaluated fields v) raw
  let bits : Fin (n.eval v)→Bool:=fun i=>raw i.val
  let l:Term d:=.constant 0
  let G:=GeneralTableau.source M n l T (registers control) (cells fields T)
  let target:=model M S (-(T.eval v:ℤ)) bits (W.eval v)
  let u:=footprint q k B n T
  have seed:=checked_input M control fields n T v bounded raw bits (fun _=>rfl)
  have check_:=GeneralTableau.checked_config M n l T _ _ v S rfl bits seed
  have length_:=GeneralTableau.ends_at M n l T (registers control) (cells fields T) v
  have order:(G.tasks v).map Assignment.dst=List.range' (n.eval v) (G.tasks v).length:=by
    rw [GeneralTableau.all_length];exact GeneralTableau.all_ranges ..
  have initial:agree (n.eval v) old target:=by
    intro i hi;exact (input_ _ hi).trans (indexed M S _ bits _ (.inl ⟨i,hi⟩)).symm
  have image_:=fresh_memory G v u old target (n.eval v) order (fun a h=>(check_ a h).1)
    (fun a h=>(check_ a h).2) initial length_.le
  constructor
  · intro i hi;exact (image_ i (hi.trans_le (Nat.le_add_right ..))).trans (initial i hi).symm
  · intro i j z hz
    have small:T.eval v+z<W.eval v:=by rw [window_value];unfold windowSize;change _<2*T.eval v+0+1;omega
    let col:Col q k B (W.eval v):=.inr (.inr (i,j),⟨T.eval v+z,small⟩)
    let idx:=loc (rowBase (n.eval v) (T.eval v) q k B (W.eval v)) (W.eval v) col
    have before:idx<u.eval v:=by
      change idx<(GeneralTableau.scratch q k B n l T).eval v
      simp only [GeneralTableau.scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count]
      exact col_lt ..
    have address_: (resultCell q n T i j).eval v+z=idx:=by
      simp only [resultCell,laneTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,base_value]
      change _=laneLoc q (rowBase (n.eval v) (T.eval v) q k B (W.eval v)) (W.eval v) (.inr (i,j)) (T.eval v+z)
      simp only [laneLoc,W];omega
    rw [address_]
    have value_:target idx=pin (-(T.eval v:ℤ)) (run M S (T.eval v)) col:=col_model M S _ bits _ (T.eval v) col
    apply (image_ idx (before.trans_eq length_.symm)).trans (value_.trans ?_)
    change (run M S (T.eval v)).tape i (-(T.eval v:ℤ)+((T.eval v+z:ℕ):ℤ)) j=_
    rw [Nat.cast_add,neg_add_cancel_left]

theorem after_prefix (q k B : ℕ) (n T : Term d) (v : Fin d→ℕ) : n.eval v≤(footprint q k B n T).eval v:=by
  simp only [footprint,GeneralTableau.scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count,rowBase];omega

theorem in_frame (q : ℕ) (n T : Term d) (v : Fin d→ℕ) (i : Fin k) (j : Fin B) (z : ℕ) (hz:z≤T.eval v):
    (resultCell q n T i j).eval v+z<(footprint q k B n T).eval v:=by
  let W:=window (.constant 0) T
  have small:T.eval v+z<W.eval v:=by rw [window_value];unfold windowSize;change _<2*T.eval v+0+1;omega
  let col:Col q k B (W.eval v):=.inr (.inr (i,j),⟨T.eval v+z,small⟩)
  have before:=col_lt (rowBase (n.eval v) (T.eval v) q k B (W.eval v)) (W.eval v) col
  change laneLoc q _ _ _ (T.eval v+z)<_ at before
  simp only [footprint,resultCell,laneTerm,GeneralTableau.scratch,Term.plus,Term.eval,Bin.eval,Term.times_value,base_value,cell_count]
  simp only [laneLoc,W,Nat.add_assoc] at before;omega

end Paper7.WordSimulation.MultiTape.ScatteredInput
#print axioms Paper7.WordSimulation.MultiTape.ScatteredInput.frame
