import Paper7.NativeMersenneInitialize
import Paper7.NativeMersenneAggregationMeaning
import Paper7.NativeJetArrayFile

/-! Source preparation, original grid evaluation, and the final
full-ring register on one finite Boolean program. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy NativePackets PermissionJetRingRegisters PermissionJetProductCell
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Polynomial
open scoped Polynomial

def code (w ell n K chosen H P:Term k):Family k:=
  .seq (load w ell n K) ((aggregate K chosen H P).code (start w ell n K))

theorem represented (w ell n K chosen H P:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n.eval v+1)
    (a j:ℕ) (pos:0<a) (Kv:K.eval v=2^a) (Hv:H.eval v=2^a/2) (pick:chosen.eval v=2^j-1):
    let S:=start w ell n K
    let xs:=payload f hm degree (w.eval v) (ell.eval v)
    let A:=AlgebraWord f (w.eval v) (ell.eval v)
    rep f hm degree (rows 0 (memory xs) ((code w ell n K chosen H P).rows v)) (S.base.eval v)
      (total A j (origin a) (rootPoint a) (evenBank (P.eval v) j a) (oddBank (P.eval v) a)):=by
  let S:=start w ell n K;let nums:=S.at_ v
  let F:=aggregate K chosen H P
  let xs:=payload f hm degree (w.eval v) (ell.eval v)
  let m:=rows 0 (memory xs) ((load w ell n K).rows v)
  have mesh:nums.L=2^(a+1):=by
    change ((Term.constant 2).times K).eval v=_;rw [Term.times_value,Kv,pow_succ];change 2*2^a=2^a*2;omega
  have center:nums.center=(origin a).val:=by
    change K.eval v=(origin a).val;rw [Kv,origin,ZMod.val_natCast_of_lt];rw [pow_succ];have p:=Nat.two_pow_pos a;omega
  have t:nums.t=(rootPoint a).val:=by change K.eval v+1=_;rw [Kv,root_val a pos]
  have actual:=execution f hm degree nums rfl (fits w ell n K v) (origin a) (rootPoint a) mesh center t F S v rfl
    (legal K chosen H P v a pos Kv) m (fun _=>1) (initialized w ell n K v f hm degree)
  have result:=actual.reg 0 _ rfl
  change rep f hm degree (rows 0 m ((F.code S).rows v)) (S.base.eval v+0*_ )
    (F.eval (origin a) (rootPoint a) v (fun _=>1) 0) at result
  rw [Nat.zero_mul,Nat.add_zero,show F=aggregate K chosen H P from rfl,
    aggregate_eval K chosen H P v _ a pos Kv Hv,pick,same_total] at result
  dsimp only;simp only [code,Family.rows,rows_append];exact result

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.represented
