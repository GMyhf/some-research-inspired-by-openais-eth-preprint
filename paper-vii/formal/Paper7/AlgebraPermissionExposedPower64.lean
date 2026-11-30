import Paper7.AlgebraPermissionExposedPublicPowers
import Paper7.NativeOneHotParameter
import Paper7.AlgebraPermissionExposedReplySlice

/-! Recover the packet exponent from the public number of columns.
The bounded power table and one-hot choice are both executed on the
same RAM. No logarithm register is given to the continuation. -/
namespace Paper7.PermissionExposedPower64
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation.ResidueSlices PermissionExposedPublicPowers

def limit (q:Term d):=(Term.constant 6).times q
def count (q:Term d):=q.plus (.constant 1)
def base (F:Family (d+1)) (q keep:Term d):=NativeFieldChoice.addressLimit F (count q) keep
def test (b q:Term d):Formula (d+1):=.bit (addr b.up (limit q).up ((Term.constant 6).times (index d)) q.up)
def program (F:Family (d+1)) (q keep:Term d):Family d:=
  let b:=base F q keep;let N:=limit q
  .seq (family b N) (NativeOneHotParameter.code F (count q) (top b N) (test b q))

theorem recovered (F:Family (d+1)) (q keep:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (k:ℕ) (exact_:q.eval v=64^k):
    agree (keep.eval v) (rows 0 m ((program F q keep).rows v)) (rows 0 m (F.rows (extend v k))):=by
  let b:=base F q keep;let N:=limit q;let a:=b.eval v;let Q:=q.eval v
  let s:=rows 0 m ((family b N).rows v);let cap:=(top b N).eval v
  have pw:Q=2^(6*k):=by change q.eval v=2^(6*k);rw [exact_,pow_mul];rfl
  have hk:k<Q+1:=by have:=Nat.lt_two_pow_self (n:=6*k);omega
  have nv:N.eval v=6*Q:=Term.times_value ..
  have end_:cap=a+(6*Q+1)*(6*Q+1):=by
    change a+((inc N).times (inc N)).eval v=_;rw [Term.times_value];change a+(N.eval v+1)*(N.eval v+1)=_;rw [nv]
  have cell (i:ℕ):(addr b.up N.up ((Term.constant 6).times (index d)) q.up).eval (extend v i)=site a (6*Q) (6*i) Q:=by
    rw [loc,Term.lifted,Term.lifted,Term.lifted,Term.times_value,PermissionExposedReplySlice.index_eval,nv];rfl
  obtain ⟨table,save⟩:=computed b N v m
  have flag:=NativeFieldChoice.live_bound F (count q) (top b N) v
  have inside (i:ℕ) (hi:i<Q+1):site a (6*Q) (6*i) Q<cap:=by
    rw [end_];exact (Cuboid.inside a (6*Q+1) 1 (6*Q+1) (6*i) 0 Q (by omega) (by decide) (by omega)).trans_eq (by rw [Nat.one_mul])
  have chosen:=NativeOneHotParameter.chosen F (count q) (top b N) (test b q) v s k hk
    (by intro i hi;change (addr b.up N.up ((Term.constant 6).times (index d)) q.up).eval (extend v i)<_;rw [cell];exact (inside i hi).trans flag) (by
      intro i hi
      change s ((addr b.up N.up ((Term.constant 6).times (index d)) q.up).eval (extend v i))=decide (i=k)
      rw [cell];have result:=table (6*i) (by rw [nv];change i<Q+1 at hi;omega) Q (by rw [nv];omega)
      change s (site a (N.eval v) (6*i) Q)=decide (Q=2^(6*i)) at result
      rw [nv] at result;rw [result,pw];apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨fun eq=>by have:=Nat.pow_right_injective (by decide:1<2) eq;omega,fun eq=>eq ▸ rfl⟩)
  have front:=NativeFieldChoice.live_bound F (count q) keep v
  have qa:a≤cap:=end_ ▸ Nat.le_add_right ..
  have small:=NativeFieldChoice.bounded F (count q) keep v k hk
  intro i hi;rw [program,Family.rows,rows_append]
  exact (chosen i ((hi.trans front).trans (qa.trans_lt flag))).trans
    (NativeFamilyMemory.congr_below a _ s m small save i (hi.trans front))

#print axioms recovered
end Paper7.PermissionExposedPower64
