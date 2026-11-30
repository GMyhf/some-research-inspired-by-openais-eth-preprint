import Paper7.NativeDfsScheduleBank
import Paper7.AlgebraDyadicHistogram

/-! Select the dyadic valuation of the actual centered mesh point by
checking its residues at two successive powers. Both quotient and
remainder are computed by bounded arithmetic on the source words. -/
namespace Paper7.NativeDfsSchedule.Point
open FinitePrecision NativePole NativeHistogram NativeGraphTable NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def sameLow (x y q:Term k):Test k:=.some_ q (.both (divMod true x.up q.up index) (divMod true y.up q.up index))
theorem same_low (x y q:Term k) (v:Fin k→ℕ) (p:0<q.eval v):
    (sameLow x y q).holds v↔x.eval v%q.eval v=y.eval v%q.eval v:=by
  change (∃j<q.eval v,(divMod true x.up q.up index).holds (extend v j) ∧ (divMod true y.up q.up index).holds (extend v j))↔_
  have small (j:ℕ):(divMod true x.up q.up index).holds (extend v j)↔j=x.eval v%q.eval v:=by
    simpa only [Term.lifted,index_value,if_true] using divMod_ok true x.up q.up index (extend v j) (by simpa only [Term.lifted] using p)
  have other (j:ℕ):(divMod true y.up q.up index).holds (extend v j)↔j=y.eval v%q.eval v:=by
    simpa only [Term.lifted,index_value,if_true] using divMod_ok true y.up q.up index (extend v j) (by simpa only [Term.lifted] using p)
  simp only [small,other];exact ⟨fun ⟨_,_,e,h⟩=>e.symm.trans h,fun e=>⟨_,Nat.mod_lt _ p,rfl,e⟩⟩

def levelTest (b u x y z:Term k):Rel k:=.and (.pure_ (less z (u.plus (.constant 1))))
  (.ex (u.plus (.constant 1)) (.and (powerAt b.up u.up z.up index)
    (.and (.pure_ (sameLow x.up y.up index)) (.not (.pure_ (sameLow x.up y.up (index.times (.constant 2))))))))

theorem tested (b u x y z:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (o t:Word h) (neq:t≠o) (xo:x.eval v=t.val) (yo:y.eval v=o.val)
    (grid:Powers m (b.eval v) (u.eval v) cap) (bound:2^(level o t)≤u.eval v):
    (levelTest b u x y z).holds v m cap↔z.eval v=level o t:=by
  let U:=u.eval v;let Z:=z.eval v
  have hit (q:ℕ) (small:Z≤U) (fq:q≤U):
      (powerAt b.up u.up z.up index).holds (extend v q) m cap↔q=2^Z:=by
    simpa only [Term.lifted,index_value] using read_power b.up u.up z.up index (extend v q) m cap
      (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using small) (by simpa only [index_value,Term.lifted] using fq)
  have pair (i:ℕ):
    (sameLow x.up y.up index).holds (extend v (2^i)) ∧ ¬(sameLow x.up y.up (index.times (.constant 2))).holds (extend v (2^i))↔i=level o t:=by
    have left_: (sameLow x.up y.up index).holds (extend v (2^i))↔i≤level o t:=by
      rw [same_low _ _ _ _ (by rw [index_value];positivity),Term.lifted,Term.lifted,index_value,xo,yo,level_ball,or_iff_right neq]
    have right_: (sameLow x.up y.up (index.times (.constant 2))).holds (extend v (2^i))↔i+1≤level o t:=by
      rw [same_low _ _ _ _ (by rw [Term.times_value,index_value];change 0<2^i*2;positivity),Term.lifted,Term.lifted,Term.times_value,index_value,xo,yo]
      change t.val%(2^i*2)=o.val%(2^i*2)↔_;rw [←pow_succ,level_ball,or_iff_right neq]
    rw [left_,right_];omega
  simp only [levelTest,Rel.holds,less_,Term.plus,Term.eval,Bin.eval]
  constructor
  · rintro ⟨small,q,fq,power,low_,high⟩
    obtain rfl: q=2^Z:=(hit q (by omega) (by omega)).mp power
    exact (pair Z).mp ⟨low_,high⟩
  · intro eq;have z0:Z≤U:=by change z.eval v≤u.eval v;rw [eq];exact (Nat.lt_two_pow_self (n:=level o t)).le.trans bound
    have yes:2^Z≤U:=by change 2^z.eval v≤_;rwa [eq]
    exact ⟨Nat.lt_succ_of_le z0,2^Z,Nat.lt_succ_of_le yes,(hit _ z0 yes).mpr rfl,(pair Z).mpr eq⟩

end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.tested
