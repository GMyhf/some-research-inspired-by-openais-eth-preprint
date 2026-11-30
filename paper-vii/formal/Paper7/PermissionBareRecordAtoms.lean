import Paper7.PermissionBareRecordRelation

/-! Import verified physical Boolean formulas into bounded record
relations. For every legal source address, the new relation evaluates
to the exact same bit as its original compiled gate expression. -/
namespace Paper7.PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
def fixed_ (b:Bool):Rel d:=.pure_ (.eq (.constant b.toNat) (.constant 1))
theorem fixed_ok (b:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (n:ℕ):(fixed_ b).holds v m n↔b=true:=by
  change b.toNat=1↔b=true;cases b <;>decide

def ite_ (c x y:Rel d):Rel d:=.or (.and c x) (.and (.not c) y)
theorem ite_ok (c x y:Rel d) (v:Fin d→ℕ) (m:ℤ→Bool) (n:ℕ) [Decidable (c.holds v m n)]:
    (ite_ c x y).holds v m n↔ if c.holds v m n then x.holds v m n else y.holds v m n:=by
  change (_∧_ ∨ ¬_ ∧ _)↔_;by_cases yes:c.holds v m n <;>simp [yes]

def row (lut:Fin 16) (p q:Rel d):Rel d:=
  ite_ p (ite_ q (fixed_ (Interpreter.truth lut true true)) (fixed_ (Interpreter.truth lut true false)))
    (ite_ q (fixed_ (Interpreter.truth lut false true)) (fixed_ (Interpreter.truth lut false false)))

theorem row_ok (lut:Fin 16) (p q:Rel d) (v:Fin d→ℕ) (m:ℤ→Bool) (n:ℕ) (x y:Bool)
    (px:p.holds v m n↔x=true) (qy:q.holds v m n↔y=true):
    (row lut p q).holds v m n↔Interpreter.truth lut x y=true:=by
  classical
  simp only [row,ite_ok,px,qy,fixed_ok];cases x <;>cases y <;>simp

def embed:{k:ℕ}→Formula k→Rel k
  | _,.bit i=>.read i
  | _,.fixed b=>fixed_ b
  | _,.op lut p q=>row lut (embed p) (embed q)
  | _,.any n p=>.ex n (embed p)
  | _,.branch x y p q=>ite_ (.pure_ (.eq x y)) (embed p) (embed q)

theorem embedded (f:Formula k) (v:Fin k→ℕ) (m:ℤ→Bool) (t:ℕ) (h:f.safe v t):
    (embed f).holds v m t ↔ f.value v m=true:=by
  classical
  induction f with
  | bit i=>exact and_iff_right h
  | fixed b=>exact fixed_ok b v m t
  | op lut p q hp hq=>exact row_ok lut _ _ v m t _ _ (hp v h.1) (hq v h.2)
  | any n p ih=>
    have safe:∀j<n.eval v,p.safe (extend v j) t:=(Formula.any_safe ..).mp h
    rw [Formula.any_value,List.any_eq_true]
    change (∃j<n.eval v,_)↔_;simp only [List.mem_range]
    constructor <;>rintro ⟨j,hj,x⟩
    · exact ⟨j,hj,(ih _ (safe j hj)).mp x⟩
    · exact ⟨j,hj,(ih _ (safe j hj)).mpr x⟩
  | branch x y p q hp hq=>
    change (ite_ _ _ _).holds _ _ _ ↔ _
    rw [ite_ok]
    simp only [Rel.holds,Test.holds]
    by_cases eq:x.eval v=y.eval v
    · simp only [Formula.safe,Formula.value,Formula.tree,if_pos eq] at h ⊢
      exact hp v h
    · simp only [Formula.safe,Formula.value,Formula.tree,if_neg eq] at h ⊢
      exact hq v h

theorem atom {f:Formula k} {v:Fin k→ℕ} {m:ℤ→Bool} {N B:ℕ} {P:Prop}
    (proof:PermissionExposedPackingFormula.Means f v m N P) (bound:N≤B):
    (embed f).holds v m B↔P:=(embedded f v m B ((f.tree v).increase bound proof.1)).trans proof.2

end Paper7.PermissionBareRecordRelation
#print axioms Paper7.PermissionBareRecordRelation.atom
