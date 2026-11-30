import Paper7.DNNFOriginalPublicOriginBits
import Paper7.WordMultiTapeFormulaYield

/-! The fixed Boolean formulas use public comparisons on positions and
actual addressed reads for all data-dependent bag ordinals. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula

def zero : Term d:=.constant 0
def inc (x : Term d):=x.plus (.constant 1)
def whenEq (x y : Term d) (yes no : Formula d):=Formula.branch x y yes no
def whenLE (x y : Term d) (yes no : Formula d):=Formula.branch (x.minus y) zero yes no
def whenLT (x y : Term d) (yes no : Formula d):=whenLE (inc x) y yes no
def eqBit (x y : Term d):=whenEq x y (.fixed true) (.fixed false)

theorem lift_eq (x y : Term d) (A B : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {a b : Bool}
    (yes : A.Yields v m dst a) (no : B.Yields v m dst b) :
    (whenEq x y A B).Yields v m dst (if x.eval v=y.eval v then a else b):=by
  apply branch_yields <;> intro h
  · simpa only [if_pos h] using yes
  · simpa only [if_neg h] using no

theorem lift_le (x y : Term d) (A B : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {a b : Bool}
    (yes : A.Yields v m dst a) (no : B.Yields v m dst b) :
    (whenLE x y A B).Yields v m dst (if x.eval v≤y.eval v then a else b):=by
  apply branch_yields
  · intro h;change x.eval v-y.eval v=0 at h
    rw [if_pos (Nat.sub_eq_zero_iff_le.mp h)];exact yes
  · intro h;change x.eval v-y.eval v≠0 at h
    rw [if_neg (by intro k;apply h;exact Nat.sub_eq_zero_of_le k)];exact no

theorem lift_lt (x y : Term d) (A B : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {a b : Bool}
    (yes : A.Yields v m dst a) (no : B.Yields v m dst b) :
    (whenLT x y A B).Yields v m dst (if x.eval v<y.eval v then a else b):=by
  exact lift_le (inc x) y A B yes no

theorem equality (x y : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) :
    (eqBit x y).Yields v m dst (decide (x.eval v=y.eval v)):=by
  apply branch_yields
  · intro e;rw [decide_eq_true e];exact fixed_yields ..
  · intro e;rw [decide_eq_false e];exact fixed_yields ..

theorem selected (pin : Pin) (k : Kind) (L H S : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {l h s : Bool}
    (low : L.Yields v m dst l) (high : H.Yields v m dst h) (slot : S.Yields v m dst s) :
    (select pin k Formula.fixed L H S).Yields v m dst (select pin k id l h s):=by
  cases pin with | tag k=>exact fixed_yields .. | child=>exact low | parent=>exact high | slot=>exact slot

theorem binary_results (f : Bool→Bool→Bool) (A B : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {a b : Bool}
    (yes : A.Yields v m dst a) (no : B.Yields v m dst b) : (binary f A B).Yields v m dst (f a b):=by
  exact ⟨⟨yes.1,no.1⟩,by rw [binary_value,yes.2,no.2]⟩

theorem any_results (n : Term d) (A : Formula (d+1)) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) (f : ℕ→Bool)
    (all_ : ∀j<n.eval v,A.Yields (extend v j) m dst (f j)) :
    (Formula.any n A).Yields v m dst ((List.range (n.eval v)).any f):=by
  refine ⟨(any_safe ..).mpr (fun j h=>(all_ _ h).1),?_⟩
  rw [any_value];apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range]
  exact exists_congr (fun j=>and_congr_right (fun h=>by rw [(all_ j h).2]))

def leafCode (pin : Pin) (off : Term d) (fresh : Formula d):=
  whenEq off zero (select pin .leaf Formula.fixed fresh (.fixed false) (.fixed false)) (.fixed false)
def nearCode (pin : Pin) (w off j : Term d) (inside : Bool) (C P : Formula d):=
  whenLT off w (select pin .edge Formula.fixed C P (eqBit off j))
    (whenEq off w (select pin .lift Formula.fixed (.fixed false) P (.fixed false))
      (if inside then whenEq off (inc w) (select pin .join Formula.fixed (.fixed false) P (.fixed false)) (.fixed false) else .fixed false))

theorem leaf_result (pin : Pin) (off : Term d) (F : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {f : Bool}
    (bit : F.Yields v m dst f) : (leafCode pin off F).Yields v m dst (leafBit pin (off.eval v) f):=by
  exact lift_eq off zero _ _ (selected pin .leaf _ _ _ bit (fixed_yields ..) (fixed_yields ..)) (fixed_yields ..)

theorem near_result (pin : Pin) (w off j : Term d) (inside : Bool) (C P : Formula d)
    {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {c p : Bool} (child : C.Yields v m dst c) (parent : P.Yields v m dst p) :
    (nearCode pin w off j inside C P).Yields v m dst (nearBit pin (w.eval v) (off.eval v) (j.eval v) inside c p):=by
  let ff:=fixed_yields false v m dst
  have pick:=selected pin .edge C P (eqBit off j) child parent (equality off j v m dst)
  have pass:=selected pin .lift _ P _ ff parent ff
  have final_:=selected pin .join _ P _ ff parent ff
  cases inside with
  | false=>
    simpa only [nearBit,Bool.false_and,Bool.false_eq_true,if_false] using lift_lt off w _ _ pick (lift_eq off w _ _ pass ff)
  | true=>
    simpa only [nearBit,Bool.true_and,decide_eq_true_eq] using lift_lt off w _ _ pick (lift_eq off w _ _ pass (lift_eq off (inc w) _ _ final_ ff))

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.near_result
