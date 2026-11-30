import Paper7.NativeDfsFileSplit
/-! Bounded comparison of two actual physical bit windows. Appended
creation-frame payloads carry their original binary depth so they can
be retrieved without interpreting an unbounded binary value as a
unary time or space parameter. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativePhysicalSlots.Stream
open PermissionBareRecordRelation NativeBinary

def same (a b:Rel k):Rel k:=.or (.and a b) (.and (.not a) (.not b))
def equal (n a b:Term k):Rel k:=.not (.ex n (.not (same (.read (a.up.plus index)) (.read (b.up.plus index)))))

theorem agrees (a b:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (same a b).holds v m C↔(a.holds v m C↔b.holds v m C):=by
  change (_ ∧ _ ∨ ¬_ ∧ ¬_)↔_;tauto

theorem equal_ (n a b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C w:ℕ) (x y:Fin w→Bool)
    (s:n.eval v=w) (l:a.eval v+w≤C) (r:b.eval v+w≤C)
    (lhs:view m (a.eval v) w=List.ofFn x) (rhs:view m (b.eval v) w=List.ofFn y):
    (equal n a b).holds v m C ↔ x=y:=by
  have left:=view_field m (a.eval v) w x lhs;have right:=view_field m (b.eval v) w y rhs
  have ok (j:ℕ) (hj:j<w):
      (same (.read (a.up.plus index)) (.read (b.up.plus index))).holds (extend v j) m C ↔ x ⟨j,hj⟩=y ⟨j,hj⟩:=by
    rw [agrees];change (((a.up.plus index).eval _<C ∧ m ((a.up.plus index).eval _)=true) ↔
      (b.up.plus index).eval _<C ∧ m ((b.up.plus index).eval _)=true) ↔ _
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    have ax:=left ⟨j,hj⟩;have by_:=right ⟨j,hj⟩
    change m (a.eval v+j:ℕ)=x ⟨j,hj⟩ at ax
    change m (b.eval v+j:ℕ)=y ⟨j,hj⟩ at by_
    rw [and_iff_right (by omega:a.eval v+j<C),and_iff_right (by omega:b.eval v+j<C),ax,by_]
    cases x ⟨j,hj⟩ <;>cases y ⟨j,hj⟩ <;>decide
  change (¬∃j<n.eval v,¬_)↔_
  rw [s];constructor
  · intro h;funext j;apply (ok j.val j.isLt).mp;by_contra fail;exact h ⟨j.val,j.isLt,fail⟩
  · intro eq h;obtain ⟨j,hj,fail⟩:=h;exact fail ((ok j hj).mpr (congrFun eq ⟨j,hj⟩))
end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.equal_
