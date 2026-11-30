import Paper7.AlgebraPermissionExposedScheduleTest

/-! Bounded searches over the physically computed table derive each
bit of both published allocator parameters from the two measured sizes. -/
namespace Paper7.PermissionExposedScheduleSearch
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree PermissionExposedPackingFormula
  PermissionExposedScheduleNumbers PermissionExposedScheduleTest PermissionExposedPublicPowers
  PermissionExposedAllocationBudget

def exists3 (n:Term d) (F:Formula (d+3)):Formula d:=.any n (.any n.up (.any n.up.up F))
theorem observed (n:Term d) (F:Formula (d+3)) (v:Fin d→ℕ) (raw:ℤ→Bool) (dst:ℕ) (P:ℕ→ℕ→ℕ→Prop)
    (every:∀a<n.eval v,∀b<n.eval v,∀c<n.eval v,Means F (Cuboid.env v a b c) raw dst (P a b c)):
    Means (exists3 n F) v raw dst (∃a<n.eval v,∃b<n.eval v,∃c<n.eval v,P a b c):=by
  apply any_;intro a ha
  apply equal (any_ n.up _ _ raw dst (fun b=>∃c<n.eval v,P a b c) ?_) (by simp only [Term.lifted])
  intro b hb
  apply equal (any_ n.up.up _ _ raw dst (P a b) ?_) (by simp only [Term.lifted])
  intro c hc
  exact every a ha b (by simpa only [Term.lifted] using hb) c (by simpa only [Term.lifted] using hc)

def compute (side:Bool) (base U Z j:Term d):Formula d:=
  let l:=Cuboid.tick d;let p:=Cuboid.level d;let f:=Cuboid.column d
  exists3 (inc U) (and_ (test base.up.up.up U.up.up.up Z.up.up.up l p f) (digitF side l f j.up.up.up))

theorem computed (s m:ℕ) (side:Bool) (base U Z j:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (dst:ℕ)
    (stored:State (base.eval v) (U.eval v) raw) (room:(top base U).eval v≤dst)
    (lo:Z.eval v=lower s m) (hi:U.eval v=limit s m):
    Means (compute side base U Z j) v raw dst ((if side then cap s m else bins s m).testBit (j.eval v)=true):=by
  let result:=fun a b c=>Chosen s m a b c ∧ Hit side a c (j.eval v)
  apply equal (observed (inc U) _ v raw dst result ?_) ?_
  · intro a ha b hb c _
    let z:=Cuboid.env v a b c
    obtain ⟨ea,eb,ec⟩:=Cuboid.selections v a b c
    have one:=checked s m base.up.up.up U.up.up.up Z.up.up.up (Cuboid.tick d) (Cuboid.level d)
      (Cuboid.column d) z raw dst
      (by simpa only [z,Cuboid.raised] using stored)
      (by simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,inc,z,Cuboid.raised] using room)
      (by simpa only [z,Cuboid.raised] using lo)
      (by rw [Cuboid.raised,ea];exact Nat.le_of_lt_succ ha)
      (by rw [Cuboid.raised,eb];exact Nat.le_of_lt_succ hb)
    have two:=actual_digit side (Cuboid.tick d) (Cuboid.column d) j.up.up.up z raw dst
    simpa only [result,z,ea,eb,ec,Cuboid.raised] using both _ _ one two
  · let e:=PermissionUniversalLinearSize.exp s m
    have size_:=fits s m
    have bit:((if side then cap s m else bins s m).testBit (j.eval v)=true) ↔ Hit side e (e/131072) (j.eval v):=by
      rw [digit,decide_eq_true_eq];rfl
    rw [bit]
    constructor
    · rintro ⟨a,_,b,_,c,_,ch,hy⟩
      obtain ⟨rfl,_,rfl⟩:=(exactly s m a b c).mp ch
      exact hy
    · intro hy
      refine ⟨e,?_,2^e,?_,e/131072,?_,(exactly ..).mpr ⟨rfl,rfl,rfl⟩,hy⟩
      all_goals change _<U.eval v+1;rw [hi];dsimp only [e] at *;omega

#print axioms computed
end Paper7.PermissionExposedScheduleSearch
