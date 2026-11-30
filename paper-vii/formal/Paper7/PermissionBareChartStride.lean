import Paper7.PermissionBareWordDigit
import Paper7.DNNFExplicitNativeFullSeats

/-! Replace a class stride while retaining the within-class ordinal.
The two products are compared by a bounded quotient/remainder search,
with every candidate bounded by the actual source coordinate. -/
namespace Paper7.PermissionBareChartStride
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open DNNF.Explicit.CanonicalHost (expand)

def change_ (H D x y:Term d):Test d:=.some_ (x.plus (.constant 1)) (.some_ H.up (.both
  (.eq ((index.up.times H.up.up).plus index) x.up.up)
  (.eq ((index.up.times D.up.up).plus index) y.up.up)))

theorem changed (H D x y:Term d) (v:Fin d→ℕ) (pos:0<H.eval v):
    (change_ H D x y).holds v ↔ y.eval v=expand (H.eval v) (D.eval v) (x.eval v):=by
  simp only [change_,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value]
  let h:=H.eval v;let d:=D.eval v;let a:=x.eval v;let b:=y.eval v
  change (∃q<a+1,∃r<h,q*h+r=a ∧ q*d+r=b)↔b=expand h d a
  constructor
  · rintro ⟨q,_,r,hr,eq,eq'⟩
    rw [←eq,expand,Nat.mul_comm q h,Nat.mul_add_div pos,Nat.div_eq_of_lt hr,Nat.add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr];exact eq'.symm
  · intro eq
    exact ⟨a/h,Nat.lt_succ_of_le (Nat.div_le_self a h),a%h,Nat.mod_lt _ pos,
      (congrArg (·+a%h) (Nat.mul_comm (a/h) h)).trans (Nat.div_add_mod a h),eq.symm⟩

end Paper7.PermissionBareChartStride
#print axioms Paper7.PermissionBareChartStride.changed
