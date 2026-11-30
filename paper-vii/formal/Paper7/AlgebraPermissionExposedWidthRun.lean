import Paper7.AlgebraPermissionExposedParameterField

/-! From the public sum n+m+1, the fixed family measures the exact
compact pointer width and then runs a continuation at that value. All
prior source and output positions below its scratch start are retained. -/
namespace Paper7.PermissionExposedWidthRun
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
  PermissionExposedPublicPowers PermissionExposedMeasuredWidth PermissionExposedLinkBlocks PermissionExposedParameterScan

def predicate (b s:Term d) (flag:Term (d+1)):Family (d+1):=
  (PermissionExposedMeasuredWidth.test b.up s.up (idx d)).source flag
def program (F:Family (d+1)) (b s live:Term d):Family d:=
  let U:=PermissionExposedMeasuredWidth.limit s;let dst:=top b U
  .seq (PermissionExposedPublicPowers.family b U)
    (PermissionExposedParameterField.program F U dst live (predicate b s))
def prepare (b s:Term d):Family d:=
  let U:=PermissionExposedMeasuredWidth.limit s;let dst:=top b U
  .seq (PermissionExposedPublicPowers.family b U)
    (PermissionExposedParameterField.capture U dst (predicate b s))

theorem run (F:Family (d+1)) (b s live:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pos:0<s.eval v):
    let q:=rows 0 m ((prepare b s).rows v)
    agree (b.eval v) q m ∧ agree (live.eval v+1) (rows 0 m ((program F b s live).rows v))
      (rows 0 q (F.rows (extend v (Nat.clog 2 (s.eval v))))):=by
  let U:=PermissionExposedMeasuredWidth.limit s;let dst:=top b U
  let g:=PermissionExposedPublicPowers.family b U;let mem:=rows 0 m (g.rows v)
  let l:=Nat.clog 2 (s.eval v)
  have uv:U.eval v=2*s.eval v:=PermissionExposedMeasuredWidth.size ..
  have lower:b.eval v≤dst.eval v:=by change _≤b.eval v+_;omega
  have inside:l≤U.eval v:=uv ▸ (bounded _ pos).1
  obtain ⟨table,old⟩:=PermissionExposedPublicPowers.computed b U v m
  let source:=PermissionExposedParameterField.writer U dst
  let count:=PermissionExposedParameterField.size U
  let cap:=PermissionExposedParameterField.limit U dst
  let f:=flag source count cap
  have key (j:ℕ) (hj:j<count.eval v):Works (dst.eval v) (predicate b s f.up) f.up (extend v j) mem (decide (l=j)):=by
    let z:=extend v j
    have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
    have ix:(idx d).eval z=j:=idx_eval ..
    have ue:(PermissionExposedMeasuredWidth.limit s.up).eval z=U.eval v:=by rw [PermissionExposedMeasuredWidth.size,lv,uv]
    have de:(top b.up (PermissionExposedMeasuredWidth.limit s.up)).eval z=dst.eval v:=by
      simp only [dst,top,Term.plus,Term.times_value,inc,Term.eval,Bin.eval,lv,ue]
    have truth:=exact_test b.up s.up (idx d) z mem (by rw [lv];exact pos)
      (by rw [lv,ue];exact table) (by rw [ix,ue];exact Nat.le_of_lt_succ hj)
    have reach:cap.eval v<f.eval v:=NativeFieldChoice.live_bound source count cap v
    have cn:dst.eval v≤cap.eval v:=by change _≤dst.eval v+_;omega
    have out:=PermissionExposedRowLocation.checked _ f.up _ z mem truth (by rw [de,lv];omega)
    simpa only [de,lv,ix] using out
  obtain ⟨kept,selected⟩:=PermissionExposedParameterField.run F U dst live (predicate b s) v mem (dst.eval v) l le_rfl inside key
  dsimp only;constructor
  · intro i hi
    simp only [prepare,Family.rows,rows_append]
    exact (kept i (hi.trans_le lower)).trans (old i hi)
  · simpa only [program,prepare,Family.rows,rows_append,g,mem,U,dst,l] using selected

#print axioms run
end Paper7.PermissionExposedWidthRun
