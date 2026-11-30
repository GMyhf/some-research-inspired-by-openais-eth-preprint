import Paper7.AlgebraPermissionExposedRankSeed

/-! Enumerate all compact indices of all physically stored flags.
The rank word starts from a genuinely written one, its failure bit
from a genuinely written zero, and its input prefix is preserved. -/
namespace Paper7.PermissionBarePrefixMachine
open PermissionExposedRankSeed PermissionExposedRankCells PermissionExposedShiftMachine PermissionExposedShiftRun
open PermissionExposedCompactRank WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages.Preparation ResidueVerdict

def base (b n:Term d):=b.plus n
def wide (n:Term d):=n.plus (.constant 1)
def unitA (b n:Term d):=(base b n).plus (.constant 1)
def gridA (b n:Term d):=(unitA b n).plus (wide n)
def grid (b n:Term d):Family d:=
  .seq (put (base b n) false) (.seq (unit_ (wide n) (unitA b n)) (emit n (wide n) (unitA b n) b (base b n) (gridA b n)))

theorem generated (b n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (flags:ℕ→Bool)
    (bits_:∀i<n.eval v,m (b.eval v+i:ℕ)=flags i):
    let out:=rows 0 m ((grid b n).rows v)
    agree ((base b n).eval v) out m ∧ ∀i≤n.eval v,∀j≤n.eval v,
      out (spot ((gridA b n).eval v) (n.eval v+1) i j)=decide (j=rank flags i):=by
  let z:=rows 0 m ((put (base b n) false).rows v)
  let u:=rows 0 z ((unit_ (wide n) (unitA b n)).rows v)
  have zA:(base b n).eval v=b.eval v+n.eval v:=rfl
  have uA:(unitA b n).eval v=(base b n).eval v+1:=rfl
  have gA:(gridA b n).eval v=(unitA b n).eval v+(wide n).eval v:=rfl
  have w:(wide n).eval v=n.eval v+1:=rfl
  obtain ⟨zero_,old⟩:=constant ((base b n).eval v) (base b n) v m false m (fun _ _=>rfl)
  obtain ⟨word,old'⟩:=bits (wide n) (unitA b n) v z
  have eb:u ((base b n).eval v)=false:=(old' _ (by omega)).trans zero_
  have f:∀i<n.eval v,u (b.eval v+i:ℕ)=flags i:=by
    intro i hi;exact (old' _ (by omega)).trans ((old _ (by omega)).trans (bits_ i hi))
  obtain ⟨keep,all_⟩:=grid_values n (wide n) (unitA b n) b (base b n) (gridA b n) v u 1 false flags
    (by omega) (by omega) (by omega) word eb f
  simp only [grid,Family.rows,rows_append]
  constructor
  · intro i hi;exact (keep i (by omega)).trans ((old' i (by omega)).trans (old i hi))
  · intro i hi j hj
    exact (all_ i hi j (by omega)).trans (one_hot flags i j)

end Paper7.PermissionBarePrefixMachine
#print axioms Paper7.PermissionBarePrefixMachine.generated
