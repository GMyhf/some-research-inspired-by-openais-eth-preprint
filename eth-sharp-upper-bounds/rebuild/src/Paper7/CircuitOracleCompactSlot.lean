import Paper7.CircuitOracleCompactChoose
import Paper7.CircuitOracleCompactBitWidth
import Paper7.CircuitOracleCompactCellView

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory PermissionUniversalPascal

structure Slot (k : ℕ) where
  mask : Formula k
  data : Formula k

def Slot.see (x : Slot k) (v : Fin k→ℕ) (m : ℤ→Bool):Option Bool:=
  if x.mask.value v m then some (x.data.value v m) else none
def skip : Slot k:=⟨.fixed false,.fixed false⟩
def always (f : Formula k):Slot k:=⟨.fixed true,f⟩
def choose (c : Formula k) (a b : Slot k):Slot k:=
  ⟨Formula.choose c a.mask b.mask,Formula.choose c a.data b.data⟩
def branch (x y : Term k) (a b : Slot k):Slot k:=⟨.branch x y a.mask b.mask,.branch x y a.data b.data⟩
def within (x y : Term k) (a : Slot k):=branch (y.minus x) (.constant 0) a skip
def singleton_ (col : Term k) (f : Formula k):=branch col (.constant 0) (always f) skip

theorem see_skip (v : Fin k→ℕ) (m : ℤ→Bool):(skip : Slot k).see v m=none:=rfl
theorem see_always (f : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):(always f).see v m=some (f.value v m):=rfl
theorem see_choose (c : Formula k) (a b : Slot k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (choose c a b).see v m=if c.value v m then a.see v m else b.see v m:=by
  cases eq:c.value v m <;>simp only [Slot.see,choose,Formula.choose_value,eq,Bool.false_eq_true,if_false,if_true]
theorem see_branch (x y : Term k) (a b : Slot k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (branch x y a b).see v m=if x.eval v=y.eval v then a.see v m else b.see v m:=by
  by_cases eq:x.eval v=y.eval v <;>simp only [Slot.see,branch,UniformTableau.branch_value,eq,if_true,if_false]
theorem see_within (x y : Term k) (a : Slot k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (within x y a).see v m=if y.eval v≤x.eval v then a.see v m else none:=by
  rw [within,see_branch];change (if y.eval v-x.eval v=0 then a.see v m else none)=_
  by_cases lo:y.eval v≤x.eval v
  · rw [if_pos lo,if_pos (by omega)]
  · rw [if_neg lo,if_neg (by omega)]
theorem see_single (col : Term k) (f : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (singleton_ col f).see v m=if col.eval v=0 then some (f.value v m) else none:=by rw [singleton_,see_branch];rfl

def span (u g : Term k):=(u.plus g).plus (.constant 2)
def common (N u g d : Term k) (bit : Formula k):Slot k:=⟨activeDigit N (span u g) d,bit⟩
theorem common_value {k B : ℕ} {raw m : ℤ→Bool} {N : Term k} {v : Fin k→ℕ} (H:Ready raw m (N.eval v) B) (u g d : Term k) (f : Formula k) (un:u.eval v≤N.eval v) (gn:g.eval v≤N.eval v):
    (common N u g d f).see v m=if d.eval v<CircuitEncoding.Code.width (u.eval v) (g.eval v) then some (f.value v m) else none:=by
  have eq:(span u g).eval v=u.eval v+g.eval v+2:=rfl
  have rule:=active_iff H (span u g) d (by rw [eq];omega) (by rw [eq];unfold bits;omega)
  unfold Slot.see common
  have same:(activeDigit N (span u g) d).value v m=true↔d.eval v<CircuitEncoding.Code.width (u.eval v) (g.eval v):=rule.trans (by rw [eq];rfl)
  by_cases yes:d.eval v<CircuitEncoding.Code.width (u.eval v) (g.eval v)
  · rw [if_pos (same.mpr yes),if_pos yes]
  · rw [if_neg (fun h=>yes (same.mp h)),if_neg yes]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.common_value



