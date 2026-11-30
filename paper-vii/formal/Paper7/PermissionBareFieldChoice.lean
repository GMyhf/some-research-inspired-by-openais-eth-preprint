import Paper7.PermissionBarePhysicalArithmetic

/-! Select a geometric field by the source's real row number, with a
single combined finite bound. Only the active branch's graph must
identify an answer at that row. -/
namespace Paper7.PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation

def choose (i n:Term k) (yes no:Field k):Field k:=
  let c:=Rel.pure_ (less i.up n.up)
  ⟨yes.limit.plus no.limit,.or (.and c yes.test) (.and (.not c) no.test)⟩

theorem choose_left (i n:Term k) (l r:Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (a x:ℕ)
    (small:i.eval v<n.eval v) (known:Exact l v m a x):Exact (choose i n l r) v m a x:=by
  refine ⟨known.1.trans_le (Nat.le_add_right ..),?_⟩;intro y
  have at_:(less i.up n.up).holds (extend v y):=(less_ ..).mpr (by simpa only [Term.lifted] using small)
  change (_∧_)∨(¬_∧_)↔_
  simp only [show (Rel.pure_ (less i.up n.up)).holds (extend v y) m a from at_,true_and,not_true_eq_false,false_and,or_false]
  exact known.2 _

theorem choose_right (i n:Term k) (l r:Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (a x:ℕ)
    (large:n.eval v ≤ i.eval v) (known:Exact r v m a x):Exact (choose i n l r) v m a x:=by
  refine ⟨known.1.trans_le (Nat.le_add_left ..),?_⟩;intro y
  have at_:¬(less i.up n.up).holds (extend v y):=fun p=>large.not_gt (by simpa only [Term.lifted] using (less_ ..).mp p)
  change (_∧_)∨(¬_∧_)↔_
  simp only [show ¬(Rel.pure_ (less i.up n.up)).holds (extend v y) m a from at_,false_and,not_false_eq_true,true_and,false_or]
  exact known.2 _

end Paper7.PermissionBarePhysicalField
#print axioms Paper7.PermissionBarePhysicalField.choose_right
