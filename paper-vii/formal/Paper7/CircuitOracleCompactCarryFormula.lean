import Paper7.CircuitOracleCompactNumberReader

namespace Paper7.CircuitLanguages.Relativized.CompactNumbers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueVerdict
open CompactWords

def bothBits (x y : Reader k) (j : Term k):=Formula.binary (· && ·) (x.bit j) (y.bit j)
def eitherBit (x y : Reader k) (j : Term k):=Formula.binary (· || ·) (x.bit j) (y.bit j)
def via (x y : Reader k) (j h : Term k):Formula k:=
  .branch (h.minus j) (.constant 0) (.fixed true) (eitherBit x y h)
def carried (x y : Reader k) (k_ : Term k):Formula k:=
  .any k_ (Formula.binary (· && ·) (bothBits x.up y.up (index_ k))
    (every k_.up (via x.up.up y.up.up (index_ k).up (index_ (k+1)))))

theorem via_iff (x y : Reader k) (j h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (via x y j h).value v m=true↔j.eval v<h.eval v→x.see v m (h.eval v)=true ∨ y.see v m (h.eval v)=true:=by
  rw [via,UniformTableau.branch_value]
  change (if h.eval v-j.eval v=0 then true else (eitherBit x y h).value v m)=true↔_
  by_cases low:j.eval v<h.eval v
  · rw [if_neg (by omega),eitherBit,Formula.binary_value,Reader.read,Reader.read,Bool.or_eq_true,imp_iff_right low]
  · rw [if_pos (by omega)];simp [low]

theorem carried_iff (x y : Reader k) (q : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (carried x y q).value v m=true↔Carries (x.see v m) (y.see v m) (q.eval v):=by
  simp only [carried,Formula.any_value,List.any_eq_true,List.mem_range,Formula.binary_value,Bool.and_eq_true,bothBits,Reader.read,
    Reader.lifted,index_,Term.eval,extend,Fin.lastCases_last,every_iff,Term.lifted,via_iff,Carries]
  constructor <;>rintro ⟨j,lt,body⟩
  · exact ⟨j,lt,body.1.1,body.1.2,body.2⟩
  · exact ⟨j,lt,⟨body.1,body.2.1⟩,body.2.2⟩

theorem carried_safe (x y : Reader k) (q : Term k) (v : Fin k→ℕ) (D K : ℕ)
    (sx:x.Fits v D K) (sy:y.Fits v D K) (bound:q.eval v≤D):
    (carried x y q).safe v K:=by
  apply (Formula.any_safe ..).mpr
  intro j hj
  let V:=extend v j
  have a:x.up.Fits V D K:=(x.lift_fits ..).mpr sx
  have b:y.up.Fits V D K:=(y.lift_fits ..).mpr sy
  have idx:(index_ k).eval V=j:=by simp [index_,V,Term.eval,extend]
  refine ⟨⟨x.up.protected _ V D K a (by rw [idx];omega), y.up.protected _ V D K b (by rw [idx];omega)⟩,?_⟩
  apply every_safe
  intro h hh
  let W:=extend V h
  have ah:x.up.up.Fits W D K:=(x.up.lift_fits ..).mpr a
  have bh:y.up.up.Fits W D K:=(y.up.lift_fits ..).mpr b
  have l:(index_ (k+1)).eval W<D:=by
    rw [Term.lifted] at hh
    have pos:(index_ (k+1)).eval W=h:=by simp [index_,W,Term.eval,extend]
    omega
  apply UniformTableau.branch_safe
  · trivial
  · exact ⟨x.up.up.protected _ W D K ah l,y.up.up.protected _ W D K bh l⟩

end Paper7.CircuitLanguages.Relativized.CompactNumbers
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.carried_iff
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.carried_safe

