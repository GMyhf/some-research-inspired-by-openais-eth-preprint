import Paper7.QuadraticVerifierPhysicalRelaySlots

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation.CountCompiler
open CompactOutput QuerySegments

theorem binary_get (xs : List Event) (i : ℕ) (b : Bool):
    (binary xs)[2*i+(if b then 1 else 0)]?=(xs.map (digit b))[i]?:=by
  induction xs generalizing i with
  | nil=>simp [binary]
  | cons e es ih=>
    cases i with
    | zero=>cases b <;>rfl
    | succ i=>
      have offset:2*(i+1)+(if b then 1 else 0)=(2*i+(if b then 1 else 0)+1)+1:=by omega
      rw [offset]
      change (first e::second e::binary es)[(_+1)+1]?=(_::es.map (digit b))[i+1]?
      simp only [List.getElem?_cons_succ];exact ih i

def twice (t : Term k):=t.plus t
def hit (j i : Term k):Formula k:=.branch j (twice i) (.fixed true) (.branch j (Walsh.successor (twice i)) (.fixed true) (.fixed false))
theorem hit_value (j i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(hit j i).value v m=true↔i.eval v=j.eval v/2:=by
  simp only [hit,UniformTableau.branch_value,twice,Walsh.successor,Term.plus,Term.eval,Bin.eval]
  split_ifs <;>simp [Formula.value,Formula.tree,Expr.value] <;>omega

def columnSlot (N S p r j : Term k):Slot k:=
  ExactWidth.Named.chosen j (hit j.up (last k))
    (branch j.up (twice (last k)) (record N.up S.up p.up r.up (last k) false) (record N.up S.up p.up r.up (last k) true))

theorem column_bit (N S p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (columnSlot N S p r j).see v m=(binary (bucket m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v)))[j.eval v]?:=by
  let h:=j.eval v/2;let V:=CounterCode.Stmt.Emitter.extend v h
  let xs:=bucket m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v)
  rw [columnSlot,ExactWidth.Named.unique_choice _ _ _ v m h (Nat.div_le_self ..) (by
    intro i _;simpa only [Term.lifted,last_at] using hit_value j.up (last k) (CounterCode.Stmt.Emitter.extend v i) m)]
  rw [see_branch]
  have d:(twice (last k)).eval V=2*h:=by simp only [V,twice,Term.plus,Term.eval,Bin.eval,last_at];omega
  change (if j.up.eval V=(twice (last k)).eval V then _ else _)=(binary xs)[j.eval v]?
  rw [Term.lifted,d]
  by_cases low:j.eval v=2*h
  · rw [if_pos low,record_bit]
    simp only [Term.lifted,last_at];change (xs.map (digit false))[h]?=_
    have eq:=binary_get xs h false
    simpa only [Bool.false_eq_true,if_false,Nat.add_zero,←low] using eq.symm
  · rw [if_neg low,record_bit]
    simp only [Term.lifted,last_at];change (xs.map (digit true))[h]?=_
    have high:j.eval v=2*h+1:=by dsimp [h] at low ⊢;omega
    have eq:=binary_get xs h true
    simpa only [if_true,←high] using eq.symm

def routed (N S r j : Term k):Slot k:=ExactWidth.Named.chosen N (Layout.terminal N.up S.up (last k)) (columnSlot N.up S.up (last k) r.up j.up)
theorem selected (N S r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):let n:=N.eval v;let s:=S.eval v;let p:=Layout.actualStage m n s
    (routed N S r j).see v m=(binary (bucket m n s p (n-p) (r.eval v)))[j.eval v]?:=by
  let n:=N.eval v;let s:=S.eval v;let p:=Layout.actualStage m n s
  have cap:p≤n:=by simpa only [Nat.zero_add] using (Layout.end_spec (Layout.running m n s) n 0).2.1
  rw [routed,ExactWidth.Named.unique_choice _ _ _ v m p cap (by
    intro t h;simpa only [Term.lifted,last_at] using Layout.terminal_value N.up S.up (last k) (CounterCode.Stmt.Emitter.extend v t) m
      (by simpa only [Term.lifted,last_at] using h))]
  simpa only [Term.lifted,last_at] using column_bit N.up S.up (last k) r.up j.up (CounterCode.Stmt.Emitter.extend v p) m

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.selected

