import Paper7.NativeIntegerCRTStep
import Paper7.NativePrimeFirstSearch
import Paper7.PermissionBarePhysicalArithmetic

namespace Paper7.NativeCRTMultiplier
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
  PermissionBarePhysicalField NativeIntegerCRT

def selection (q base:Term k):PermissionBarePhysicalField.Field k:=⟨q,.and (.pure_ (less index q.up)) (.read (base.up.plus index))⟩

theorem selected (q base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap x:ℕ)
    (small:x<q.eval v) (fit:base.eval v+q.eval v≤cap)
    (values:∀j<q.eval v,m (base.eval v+j:ℕ)=decide (j=x)):
    Exact (selection q base) v m cap x:=by
  refine ⟨small,?_⟩
  intro y
  change (less index q.up).holds (extend v y) ∧
    ((base.up.plus index).eval (extend v y)<cap ∧ m ((base.up.plus index).eval (extend v y))=true) ↔ y=x
  rw [less_,index_value,Term.lifted]
  have at_:(base.up.plus index).eval (extend v y)=base.eval v+y:=by
    change base.up.eval (extend v y)+index.eval (extend v y)=_;rw [Term.lifted,index_value]
  rw [at_]
  constructor
  · rintro ⟨yq,_,bit⟩;rw [values y yq,decide_eq_true_eq] at bit;exact bit
  · intro eq;subst y
    exact ⟨small,by omega,by rw [values x small];simp⟩

def inverseTest (q a b:Term k):Test k:=.both (divMod true (a.times b) q (.constant 1))
  (.neg (.some_ b (divMod true (a.up.times index) q.up (.constant 1))))

theorem inverse_test (q a b:Term k) (v:Fin k→ℕ) (prime:(q.eval v).Prime)
    (unit_:a.eval v%q.eval v≠0) (small:b.eval v<q.eval v):
    (inverseTest q a b).holds v ↔ b.eval v=inverse (q.eval v) (a.eval v):=by
  have one (t:Term k):(divMod true (a.times t) q (.constant 1)).holds v ↔ a.eval v*t.eval v%q.eval v=1:=by
    rw [divMod_ok true _ _ _ v prime.pos,Term.times_value]
    exact eq_comm
  have earlier (u:ℕ):(divMod true (a.up.times index) q.up (.constant 1)).holds (extend v u) ↔
      a.eval v*u%q.eval v=1:=by
    rw [divMod_ok true _ _ _ (extend v u) (by rw [Term.lifted];exact prime.pos),Term.times_value,Term.lifted,index_value,Term.lifted]
    exact eq_comm
  change (divMod true (a.times b) q (.constant 1)).holds v ∧
    (¬∃u<b.eval v,(divMod true (a.up.times index) q.up (.constant 1)).holds (extend v u)) ↔ _
  simp only [one,earlier,not_exists,not_and]
  have found:∃u<q.eval v,decide (a.eval v*u%q.eval v=1)=true:=by
    obtain ⟨u,hu,eq⟩:=inverse_exists (q.eval v) (a.eval v) prime unit_
    exact ⟨u,hu,by simp [eq]⟩
  simpa only [decide_eq_true_eq,decide_eq_false_iff_not] using
    NativePrimeLogarithm.first_value (fun u=>decide (a.eval v*u%q.eval v=1)) (q.eval v) (b.eval v) small found

def inversion (q:PermissionBarePhysicalField.Field k) (a:PermissionBarePhysicalField.Field k):PermissionBarePhysicalField.Field k:=execute ![a,q] q.limit
  (fun args out=>.pure_ (.both (less out (args 1)) (inverseTest (args 1) (args 0) out)))

theorem inverted {Q A:PermissionBarePhysicalField.Field k} {v:Fin k→ℕ} {m:ℤ→Bool} {cap q a:ℕ}
    (hq:Exact Q v m cap q) (ha:Exact A v m cap a) (prime:q.Prime) (unit_:a%q≠0):
    Exact (inversion Q A) v m cap (inverse q a):=by
  have bound:=inverse_ok q a prime unit_
  refine executed ![A,Q] Q.limit _ v m cap ![a,q] (inverse q a)
    (lift2 ha hq) (bound.1.trans hq.1) ?_
  intro s u out e values
  have av:(u 0).eval e=a:=values 0
  have qv:(u 1).eval e=q:=values 1
  change ((less out (u 1)).holds e ∧ (inverseTest (u 1) (u 0) out).holds e) ↔ _
  rw [less_,qv]
  constructor
  · rintro ⟨small,hit⟩
    have iff_:=inverse_test (u 1) (u 0) out e (by rw [qv];exact prime) (by rw [av,qv];exact unit_) (by rwa [qv])
    rw [av,qv] at iff_;exact iff_.mp hit
  · intro eq
    refine ⟨by rw [eq];exact bound.1,?_⟩
    apply (inverse_test (u 1) (u 0) out e (by rw [qv];exact prime) (by rw [av,qv];exact unit_)
      (by rw [qv,eq];exact bound.1)).mpr
    rw [av,qv];exact eq

def multiplierField (q mr xr rr:PermissionBarePhysicalField.Field k):PermissionBarePhysicalField.Field k:=
  (((rr.add q).sub xr).mul (inversion q mr)).rem q

theorem multiplied {Q M X R:PermissionBarePhysicalField.Field k} {v:Fin k→ℕ} {mem:ℤ→Bool} {cap q m x r:ℕ}
    (hq:Exact Q v mem cap q) (hm:Exact M v mem cap m) (hx:Exact X v mem cap x) (hr:Exact R v mem cap r)
    (prime:q.Prime) (unit_:m%q≠0):
    Exact (multiplierField Q M X R) v mem cap (((r+q-x)*inverse q m)%q):=by
  exact (((hr.plus hq).minus hx).times (inverted hq hm prime unit_)).mod hq prime.pos

end Paper7.NativeCRTMultiplier
#print axioms Paper7.NativeCRTMultiplier.multiplied
