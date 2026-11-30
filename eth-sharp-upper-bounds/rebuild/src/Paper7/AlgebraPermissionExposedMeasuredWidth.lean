import Paper7.AlgebraPermissionExposedRowLocation
import Paper7.AlgebraPermissionExposedScheduleTest
import Paper7.AlgebraPermissionExposedWritePositions

/-! The compact target header uses the ceiling base-two logarithm of
its actual declared variable and clause counts. A bounded dyadic table
produced on the same memory decides the exact width. -/
namespace Paper7.PermissionExposedMeasuredWidth
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation ResidueVerdict
  PermissionExposedPublicPowers PermissionExposedPackingFormula PermissionExposedScheduleTest PermissionExposedLinkBlocks

def Satisfied (s l p:ℕ):Prop:=p=2^l ∧ s≤p ∧ (l=0 ∨ p<2*s)
theorem unique (s l p:ℕ) :Satisfied s l p ↔ l=Nat.clog 2 s ∧ p=2^l:=by
  let L:=Nat.clog 2 s
  constructor
  · rintro ⟨value_,lo,last⟩
    have low:L≤l:=(Nat.clog_le_iff_le_pow (by decide)).mpr (lo.trans_eq value_)
    refine ⟨le_antisymm ?_ low,value_⟩
    rcases last with rfl|hi
    · exact Nat.zero_le _
    · by_contra bad
      have reach:s≤2^(l-1):=(Nat.le_pow_clog (by decide) s).trans (Nat.pow_le_pow_right (by decide) (show L≤l-1 by omega))
      have factor:2^(l-1)*2=2^l:=by rw [←pow_succ,show l-1+1=l by omega]
      omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨rfl,Nat.le_pow_clog (by decide) s,?_⟩
    by_cases zero:Nat.clog 2 s=0
    · exact .inl zero
    · right
      have prev:= (Nat.lt_clog_iff_pow_lt (by decide)).mp (show Nat.clog 2 s-1<Nat.clog 2 s by omega)
      have factor:2^(Nat.clog 2 s-1)*2=2^Nat.clog 2 s:=by rw [←pow_succ,show Nat.clog 2 s-1+1=Nat.clog 2 s by omega]
      omega

theorem bounded (s:ℕ) (pos:0<s):Nat.clog 2 s≤2*s ∧ 2^Nat.clog 2 s≤2*s:=by
  have law: Satisfied s (Nat.clog 2 s) (2^Nat.clog 2 s):=(unique s _ _).mpr ⟨rfl,rfl⟩
  have rhs:2^Nat.clog 2 s≤2*s:=by
    rcases law.2.2 with zero|lt
    · rw [zero,pow_zero];omega
    · exact lt.le
  exact ⟨Nat.lt_two_pow_self.le.trans rhs,rhs⟩

def limit (s:Term d):=(Term.constant 2).times s
def check (b s l p:Term d):Formula d:=
  and_ (.bit (addr b (limit s) l p)) (and_ (leF s p) (or_ (eqF l (.constant 0)) (ltF p (limit s))))
def test (b s l:Term d):Formula d:=.any (inc (limit s)) (check b.up s.up l.up (idx d))

theorem size (s:Term d) (v:Fin d→ℕ):(limit s).eval v=2*s.eval v:=by simp only [limit,Term.times_value,Term.eval]
theorem reads (b s l p:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool)
    (stored:State (b.eval v) ((limit s).eval v) raw) (a:l.eval v≤(limit s).eval v) (c:p.eval v≤(limit s).eval v):
    Means (check b s l p) v raw ((top b (limit s)).eval v) (Satisfied (s.eval v) (l.eval v) (p.eval v)):=by
  let N:=(top b (limit s)).eval v
  have byte:Means (.bit (addr b (limit s) l p)) v raw N (p.eval v=2^l.eval v):=by
    apply read_
    · rw [loc];have q:=Cuboid.inside (b.eval v) ((limit s).eval v+1) 1 ((limit s).eval v+1) (l.eval v) 0 (p.eval v)
        (by omega) (by decide) (by omega)
      rw [Nat.one_mul] at q;change _<b.eval v+((inc (limit s)).times (inc (limit s))).eval v;rw [Term.times_value];exact q
    · rw [loc,stored _ a _ c,decide_eq_true_eq]
  have rest:=both _ _ (le_checked s p v raw N)
    (either _ _ (eq_checked l (.constant 0) v raw N) (lt_checked p (limit s) v raw N))
  simpa only [check,and_,or_,Satisfied,size,Term.eval] using both _ _ byte rest

theorem exact_test (b s l:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pos:0<s.eval v)
    (stored:State (b.eval v) ((limit s).eval v) m) (a:l.eval v≤(limit s).eval v):
    Means (test b s l) v m ((top b (limit s)).eval v) (Nat.clog 2 (s.eval v)=l.eval v):=by
  apply equal (any_ _ _ v m _ (fun j=>Satisfied (s.eval v) (l.eval v) j) ?_) ?_
  · intro j hj;let z:=extend v j
    have lv (q:Term d):q.up.eval z=q.eval v:=Term.lifted ..
    have ix:(idx d).eval z=j:=idx_eval ..
    have u:(limit s.up).eval z=(limit s).eval v:=by rw [size,lv,size]
    have endpoint:(top b.up (limit s.up)).eval z=(top b (limit s)).eval v:=by
      simp only [top,Term.plus,Term.times_value,inc,Term.eval,Bin.eval,lv,u]
    have rs:=reads b.up s.up l.up (idx d) z m (by rwa [lv,u]) (by rwa [lv,u]) (by rw [ix,u];exact Nat.le_of_lt_succ hj)
    simpa only [lv,ix,endpoint] using rs
  · constructor
    · rintro ⟨p,_,law⟩;exact ((unique _ _ _).mp law).1.symm
    · intro eq
      refine ⟨2^l.eval v,?_,(unique _ _ _).mpr ⟨eq.symm,rfl⟩⟩
      change _<(limit s).eval v+1
      rw [←eq,size];exact Nat.lt_succ_of_le (bounded _ pos).2

#print axioms exact_test
end Paper7.PermissionExposedMeasuredWidth
