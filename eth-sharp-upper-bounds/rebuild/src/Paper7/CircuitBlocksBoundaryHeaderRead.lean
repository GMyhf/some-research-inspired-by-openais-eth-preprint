import Paper7.CircuitBlocksBoundaryWordPlan
import Paper7.CircuitLanguageExplicitSource

namespace Paper7.CircuitBlocks.Boundary.Emit
open NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphQuery
open PermissionBareRecordRelation CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def unaryRel (a n:Term k):Rel k:=
  .and (.not (.ex n (.not (.read (a.up.plus index))))) (.not (.read (a.plus n)))
theorem unary_match (a n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (fit:a.eval v+n.eval v<cap):
    (unaryRel a n).holds v m cap↔ResidueHeaders.Header m (a.eval v) (n.eval v):=by
  rw [ResidueHeaders.spec];simp only [unaryRel,Rel.holds,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  constructor
  · rintro ⟨h,t⟩;refine ⟨?_,Bool.eq_false_iff.mpr (fun bit=>t ⟨fit,bit⟩)⟩
    intro i hi;by_contra bad;exact h ⟨i,hi,fun yes=>bad yes.2⟩
  · rintro ⟨h,t⟩;constructor
    · rintro ⟨i,hi,miss⟩;exact miss ⟨by omega,h i hi⟩
    · rintro ⟨_,bit⟩;rw [t] at bit;contradiction

def bindUnary (lim a:Term k) (body:Plan (k+1)):Plan k:=bind_ (succT lim) (unaryRel a.up index) body
theorem unary_bind (lim a:Term k) (body:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U n:ℕ)
    (given:ResidueHeaders.Header m (a.eval v) n) (small:n≤lim.eval v) (cost:lim.eval v+1≤U) (space:a.eval v+lim.eval v<cap):
    text_ U m cap (bindUnary lim a body) v=text_ U m cap body (extend v n):=by
  apply bound_choice (succT lim) (unaryRel a.up index) body _ _ _ _ _ (Nat.lt_succ_of_le small) cost
  intro j hj;change j<lim.eval v+1 at hj
  have one:=unary_match a.up index (extend v j) m cap (by rw [Term.lifted,index_value];omega)
  rw [Term.lifted,index_value] at one;apply one.trans
  exact ⟨fun ok=>ExplicitFile.unique_header _ _ _ _ ok given,fun eq=>eq.symm ▸ given⟩

def exactNat (base lim a w x:Term k):Rel k:=
  .and (.not (lowerPower base lim w x)) (numeral base lim a w x)

theorem literal_match (base lim a w x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap z:ℕ)
    (grid:Powers m (base.eval v) (lim.eval v) cap) (wide:w.eval v≤lim.eval v) (size:x.eval v≤lim.eval v)
    (room:a.eval v+w.eval v≤cap) (fits:z<2^w.eval v) (raw:view m (a.eval v) (w.eval v)=CircuitEncoding.Code.field (w.eval v) z):
    (exactNat base lim a w x).holds v m cap↔x.eval v=z:=by
  change (¬(lowerPower base lim w x).holds v m cap ∧ (numeral base lim a w x).holds v m cap)↔_
  rw [lower_ base lim w x v m cap grid wide size,not_le]
  by_cases yes:x.eval v<2^w.eval v
  · rw [and_iff_right yes,checked base lim a w x v m cap z grid wide size room fits yes raw];exact eq_comm
  · exact iff_of_false (fun h=>yes h.1) (fun eq=>yes (eq ▸ fits))

def bindField (base lim a w:Term k) (body:Plan (k+1)):Plan k:=
  bind_ (succT lim) (exactNat base.up lim.up a.up w.up index) body

theorem field_bind (base lim a w:Term k) (body:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U z:ℕ)
    (grid:Powers m (base.eval v) (lim.eval v) cap) (wide:w.eval v≤lim.eval v) (bound:z≤lim.eval v) (max_:lim.eval v+1≤U)
    (room:a.eval v+w.eval v≤cap) (fits:z<2^w.eval v) (raw:view m (a.eval v) (w.eval v)=CircuitEncoding.Code.field (w.eval v) z):
    text_ U m cap (bindField base lim a w body) v=text_ U m cap body (extend v z):=by
  apply bound_choice (succT lim) _ body _ _ _ _ _ (Nat.lt_succ_of_le bound) max_
  intro j hj;change j<lim.eval v+1 at hj
  simpa only [Term.lifted,index_value] using literal_match base.up lim.up a.up w.up index (extend v j) m cap z
    (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using wide)
    (by rw [Term.lifted,index_value];omega) (by simpa only [Term.lifted] using room)
    (by simpa only [Term.lifted] using fits) (by simpa only [Term.lifted] using raw)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.unary_bind
#print axioms Paper7.CircuitBlocks.Boundary.Emit.field_bind

