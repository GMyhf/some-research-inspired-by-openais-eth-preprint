import Paper7.WordMultiTapeFormulaYield

/-! Boolean source formulas carry both the original truth predicate
and their actual backward-address condition at a specified output cell. -/
namespace Paper7.PermissionExposedPackingFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open Formula

def Means (f:Formula d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ) (p:Prop):Prop:=f.safe v dst ∧ (f.value v m=true ↔ p)

theorem equal {f:Formula d} {p q:Prop} (h:Means f v m t p) (e:p↔q):Means f v m t q:=⟨h.1,h.2.trans e⟩
theorem yes (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ):Means (.fixed true) v m dst True:=⟨trivial,by change (true=true ↔ True);simp⟩
theorem no (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ):Means (.fixed false) v m dst False:=⟨trivial,by change (false=true ↔ False);simp⟩
theorem read_ (a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (t:ℕ) {p:Prop}
    (lo:a.eval v<t) (bit:m (a.eval v)=true ↔ p):Means (.bit a) v m t p:=⟨lo,bit⟩
theorem negative (a:Formula d) {p:Prop} (h:Means a v m t p):Means (same false a) v m t (¬p):=by
  refine ⟨⟨h.1,trivial⟩,?_⟩
  rw [same_value,decide_eq_true_eq,←Bool.not_eq_true,h.2]
theorem both (a b:Formula d) {p q:Prop} (ha:Means a v m t p) (hb:Means b v m t q):
    Means (binary (· && ·) a b) v m t (p∧q):=by
  exact ⟨⟨ha.1,hb.1⟩,by rw [binary_value,Bool.and_eq_true,ha.2,hb.2]⟩
theorem either (a b:Formula d) {p q:Prop} (ha:Means a v m t p) (hb:Means b v m t q):
    Means (binary (· || ·) a b) v m t (p∨q):=by
  exact ⟨⟨ha.1,hb.1⟩,by rw [binary_value,Bool.or_eq_true,ha.2,hb.2]⟩
theorem any_ (n:Term d) (f:Formula (d+1)) (v:Fin d→ℕ) (m:ℤ→Bool) (t:ℕ) (p:ℕ→Prop)
    (each:∀j<n.eval v,Means f (extend v j) m t (p j)):
    Means (.any n f) v m t (∃j<n.eval v,p j):=by
  refine ⟨(any_safe ..).mpr (fun j h=>(each j h).1),?_⟩
  rw [any_value,List.any_eq_true]
  constructor
  · rintro ⟨j,h,b⟩;exact ⟨j,List.mem_range.mp h,(each _ (List.mem_range.mp h)).2.mp b⟩
  · rintro ⟨j,h,b⟩;exact ⟨j,List.mem_range.mpr h,(each _ h).2.mpr b⟩
theorem if_true (a b:Term d) (x y:Formula d) {p:Prop} (eq:a.eval v=b.eval v)
    (h:Means x v m t p):Means (.branch a b x y) v m t p:=by simpa only [Means,safe,value,tree,if_pos eq] using h
theorem if_false (a b:Term d) (x y:Formula d) {p:Prop} (eq:a.eval v≠b.eval v)
    (h:Means y v m t p):Means (.branch a b x y) v m t p:=by simpa only [Means,safe,value,tree,if_neg eq] using h

def eqF (a b:Term d):Formula d:=.branch a b (.fixed true) (.fixed false)
theorem eq_checked (a b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (t:ℕ):Means (eqF a b) v m t (a.eval v=b.eval v):=by
  by_cases eq:a.eval v=b.eval v
  · exact if_true a b _ _ eq (equal (yes ..) (by simp [eq]))
  · exact if_false a b _ _ eq (equal (no ..) (by simp [eq]))

#print axioms any_
end Paper7.PermissionExposedPackingFormula
