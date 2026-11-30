import Paper7.AlgebraPermissionExposedPublicPowers
import Paper7.AlgebraPermissionExposedScheduleNumbers

/-! Elementary comparisons of the actual public loop coordinates,
together with one real bit of the computed power grid, decide exactly
the published logarithm, dyadic power and integral quotient. -/
namespace Paper7.PermissionExposedScheduleTest
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree PermissionExposedPackingFormula
  PermissionExposedScheduleNumbers PermissionExposedPublicPowers

def and_ (a b:Formula d):Formula d:=.binary (· && ·) a b
def or_ (a b:Formula d):Formula d:=.binary (· || ·) a b
def leF (a b:Term d):Formula d:=eqF (a.minus b) (.constant 0)
def ltF (a b:Term d):Formula d:=leF (inc a) b
theorem le_checked (a b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ):Means (leF a b) v m N (a.eval v≤b.eval v):=by
  apply equal (eq_checked ..);exact Nat.sub_eq_zero_iff_le
theorem lt_checked (a b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ):Means (ltF a b) v m N (a.eval v<b.eval v):=by
  exact le_checked (inc a) b v m N

def test (base U Z l p f:Term d):Formula d:=
  let floor:Term d:=.constant 131072;let twice:=(Term.constant 2).times Z
  and_ (leF floor l) (and_ (.bit (addr base U l p)) (and_ (leF Z p)
    (and_ (or_ (eqF l floor) (ltF p twice)) (and_ (leF (f.times floor) l) (ltF l ((inc f).times floor))))))
def State (base U:ℕ) (m:ℤ→Bool):Prop:=∀a≤U,∀b≤U,m (site base U a b)=decide (b=2^a)

theorem checked (s m:ℕ) (base U Z l p f:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (dst:ℕ)
    (stored:State (base.eval v) (U.eval v) raw) (room:(top base U).eval v≤dst)
    (z:Z.eval v=lower s m) (a:l.eval v≤U.eval v) (b:p.eval v≤U.eval v):
    Means (test base U Z l p f) v raw dst (Chosen s m (l.eval v) (p.eval v) (f.eval v)):=by
  let floor:Term d:=.constant 131072
  have value_:Means (.bit (addr base U l p)) v raw dst (p.eval v=2^(l.eval v)):=by
    apply read_
    · rw [loc]
      have bound:=Cuboid.inside (base.eval v) (U.eval v+1) 1 (U.eval v+1) (l.eval v) 0 (p.eval v)
        (by omega) (by decide) (by omega)
      rw [Nat.one_mul] at bound
      have end_:(top base U).eval v=base.eval v+(U.eval v+1)*(U.eval v+1):=by
        change base.eval v+((inc U).times (inc U)).eval v=_;rw [Term.times_value];rfl
      exact bound.trans_le (end_ ▸ room)
    · rw [loc,stored _ a _ b,decide_eq_true_eq]
  have flag:=both _ _ (le_checked floor l v raw dst)
    (both _ _ value_ (both _ _ (le_checked Z p v raw dst)
      (both _ _ (either _ _ (eq_checked l floor v raw dst) (lt_checked p ((Term.constant 2).times Z) v raw dst))
        (both _ _ (le_checked (f.times floor) l v raw dst) (lt_checked l ((inc f).times floor) v raw dst)))))
  simpa only [test,and_,or_,floor,Chosen,Term.times_value,inc,Term.plus,Term.eval,Bin.eval,z] using flag

def shortT (f:Term d):=((Term.constant 2).times f).minus (.constant 2)
def shiftT (l f:Term d):=(l.minus (((Term.constant 13).times ((Term.constant 2).times f)).plus (.constant 4))).plus (shortT f)
def digitF (side:Bool) (l f j:Term d):Formula d:=
  if side then or_ (eqF j ((shiftT l f).plus (.constant 2))) (eqF j ((shiftT l f).plus (.constant 3)))
  else eqF j ((Term.constant 6).times (shortT f))
def Hit (side:Bool) (l f j:ℕ):Prop:=
  if side then j=shift l f+2 ∨ j=shift l f+3 else j=6*short_ f
theorem actual_digit (side:Bool) (l f j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ):
    Means (digitF side l f j) v m dst (Hit side (l.eval v) (f.eval v) (j.eval v)):=by
  cases side with
  | false=>
    apply equal (eq_checked ..)
    simp only [Hit,shortT,short_,Term.times_value,Term.minus,Term.eval,Bin.eval,Bool.false_eq_true,ite_false]
  | true=>
    apply equal (either _ _ (eq_checked ..) (eq_checked ..))
    simp only [Hit,shiftT,PermissionExposedScheduleNumbers.shift,shortT,short_,Term.plus,Term.times_value,Term.minus,Term.eval,Bin.eval,ite_true]

#print axioms checked
#print axioms actual_digit
end Paper7.PermissionExposedScheduleTest
