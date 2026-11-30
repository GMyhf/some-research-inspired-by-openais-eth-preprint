import Paper7.CircuitLanguageExplicitGate
import Paper7.CircuitEncodingFields

/-! Each physical gate's validity flag and output agree with the
original circuit parser, with every possible bit pattern admitted
by that parser and with the same relative predecessor addressing. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitGate
open CircuitEncoding CircuitEncoding.Code

def Record.build (r : Record) (w i : ℕ):=Code.build w i r.t r.u r.a r.b r.c r.d r.x r.y

theorem wire_some (w i p : ℕ):(Code.wire w i p).isSome=decide (p<w+i):=by
  unfold Code.wire;split
  · rename_i h;simp [show p<w+i by omega]
  · rename_i h;split
    · rename_i h';simp [show p<w+i by omega]
    · rename_i h';simp [show ¬p<w+i by omega]

theorem wire_index {v : Wire (Fin w) i} (p : ℕ) (ok : Code.wire w i p=some v) : Code.address v=p:=by
  unfold Code.wire at ok;split at ok
  · have eq:=Option.some.inj ok;subst v;rfl
  · split at ok
    · rename_i h;have eq:=Option.some.inj ok;subst v;change w+(p-w)=p;omega
    · contradiction

theorem admissible_iff (r : Record) (w i : ℕ):
    r.legal (decide (r.x<w+i)) (decide (r.y<w+i))=(r.build w i).isSome:=by
  rcases r with ⟨t,u,a,b,c,d,x,y⟩
  rw [←wire_some,←wire_some]
  cases t <;>cases u <;>cases hx:Code.wire w i x <;>cases hy:Code.wire w i y <;>
    simp [Record.legal,Record.build,admissible,mux,Code.build,hx,hy]

theorem interpreted (r : Record) (w i : ℕ) (f : ℕ→Bool) (env : Wire (Fin w) i→Bool)
    (ok : ∀p, f (Code.address p)=env p) (op : Op (Fin w) i) (valid : r.build w i=some op):
    r.result (decide (r.x<w+i) && f r.x) (decide (r.y<w+i) && f r.y)=op.apply env:=by
  rcases r with ⟨t,u,a,b,c,d,x,y⟩
  have lookup_ {z : ℕ} {p : Wire (Fin w) i} (hit:Code.wire w i z=some p):
      (decide (z<w+i) && f z)=env p:=by
    have same:=wire_index z hit
    rw [←same,decide_eq_true (Code.address_lt p),Bool.true_and,ok]
  cases t <;>cases u
  · have eq:=Option.some.inj valid;subst op;rfl
  · cases h:Code.wire w i x with
    | none=>simp [Record.build,Code.build,h] at valid
    | some p=>
      simp [Record.build,Code.build,h] at valid
      subst op;change (if decide (x<w+i) && f x then b else a)=_;rw [lookup_ h];rfl
  · cases hx:Code.wire w i x with
    | none=>simp [Record.build,Code.build,hx] at valid
    | some p=>cases hy:Code.wire w i y with
      | none=>simp [Record.build,Code.build,hx,hy] at valid
      | some q=>
        simp [Record.build,Code.build,hx,hy] at valid
        subst op
        change (if decide (x<w+i) && f x then (if decide (y<w+i) && f y then d else c)
          else (if decide (y<w+i) && f y then b else a))=_
        rw [lookup_ hx,lookup_ hy];rfl
  · contradiction

end Paper7.CircuitLanguages.Preparation.ExplicitGate
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitGate.interpreted


