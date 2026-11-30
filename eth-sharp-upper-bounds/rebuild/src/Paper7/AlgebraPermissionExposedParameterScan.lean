import Paper7.NativeFieldChoice
import Paper7.CircuitLanguageResidueReadback

/-! Recover a numerical parameter by scanning an actual formula-file
table. Each candidate runs a computed Boolean test; precisely the true
candidate executes its continuation. The test and continuation share
one physical memory and all their temporary addresses are charged. -/
namespace Paper7.PermissionExposedParameterScan
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueVerdict

def flag (F:Family (d+1)) (n live:Term d):=NativeFieldChoice.addressLimit F n live
def check (F:Family (d+1)) (n live:Term d) (predicate:Term (d+1)→Family (d+1)):Family (d+1):=
  let b:=(flag F n live).up
  .seq (predicate b) (NativeFamilyGuard.template F b)
def code (F:Family (d+1)) (n live:Term d) (predicate:Term (d+1)→Family (d+1)):Family d:=.each n (check F n live predicate)
theorem room (F:Family d) (b:Term d) (v:Fin d→ℕ):b.eval v<(NativeFamilyGuard.ceiling F b).eval v:=by
  change b.eval v<(feeTerm _ _).eval v+(b.eval v+1);omega

theorem selected (F:Family (d+1)) (n live:Term d) (pred:Term (d+1)→Family (d+1))
    (v:Fin d→ℕ) (raw:ℤ→Bool) (N x:ℕ) (src:N≤live.eval v) (exists_:x<n.eval v)
    (key:∀i<n.eval v,Works N (pred (flag F n live).up) (flag F n live).up (extend v i) raw (decide (x=i)))
    (immutable:agree N (rows 0 raw (F.rows (extend v x))) raw):
    agree (live.eval v+1) (rows 0 raw ((code F n live pred).rows v)) (rows 0 raw (F.rows (extend v x))):=by
  let b:=flag F n live;let K:=b.eval v;let A:=check F n live pred
  let final_:=rows 0 raw (F.rows (extend v x))
  let run:=fun t=>rows 0 raw ((List.range t).flatMap fun i=>A.rows (extend v i))
  have top:live.eval v<K:=NativeFieldChoice.live_bound F n live v
  have safe (t:ℕ) (ht:t<n.eval v):Inside K (F.rows (extend v t)):=NativeFieldChoice.bounded F n live v t ht
  have loop_ (t:ℕ) (tmax:t≤n.eval v):∀j:ℕ,j<K → run t j=if x<t then final_ j else raw j:=by
    induction t with
    | zero=>intro j _;rfl
    | succ t ih=>
      have ht:t<n.eval v:=by omega
      have prev:=ih ht.le
      let m:=run t;let z:=extend v t
      have before:agree N m raw:=by
        intro j hj
        have at_:=prev j (by omega)
        by_cases hit:x<t
        · exact (at_.trans (if_pos hit)).trans (immutable j hj)
        · exact at_.trans (if_neg hit)
      let mid:=rows 0 m ((pred b.up).rows z)
      obtain ⟨computed,saved⟩:=key t ht m before
      have bv:b.up.eval z=K:=Term.lifted ..
      have f:mid (b.up.eval z)=decide (x=t):=computed
      have retain:agree K mid m:=by intro j hj;exact saved j (bv ▸ hj)
      have step:run (t+1)=rows 0 mid ((NativeFamilyGuard.template F b.up).rows z):=by
        simp only [run,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
        simp only [A,check,Family.rows,rows_append];rfl
      intro j hj
      have g:=NativeFamilyGuard.executed F b.up z mid j (hj.trans (bv ▸ room F b.up z))
      rw [step,g,f]
      by_cases now:x=t
      · have init:agree K mid raw:=fun i hi=>(retain i hi).trans ((prev i hi).trans (if_neg (by omega)))
        have same:=NativeFamilyMemory.congr_below K (F.rows z) mid raw (safe t ht) init j hj
        rw [decide_eq_true now,if_pos rfl,if_pos (by omega:x<t+1),same]
        exact congrArg (fun i=>(rows 0 raw (F.rows (extend v i))) j) now.symm
      · simp only [decide_eq_false now,Bool.false_eq_true,ite_false]
        exact (retain _ hj).trans ((prev _ hj).trans (by by_cases hit:x<t <;> simp [hit,show (x<t+1)↔x<t by omega]))
  intro j hj
  exact (loop_ (n.eval v) le_rfl j (by omega)).trans (if_pos exists_)

#print axioms selected
end Paper7.PermissionExposedParameterScan
