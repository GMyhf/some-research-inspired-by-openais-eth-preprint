import Paper7.AlgebraPermissionExposedParameterField

/-! The number of occupied variable names is read from the terminal
row of the physical original occurrence-rank table. Its predicate is
frozen before any output is allowed to overwrite the old table. -/
namespace Paper7.PermissionExposedUsedRun
open DefinitionalCNF CNFCloning PermissionExposedUsed PermissionExposedCompactRank PermissionExposedSourceLocation
  PermissionExposedShiftMachine PermissionExposedLinkBlocks PermissionExposedParameterScan PermissionExposedPackingFormula
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def selectBit (a:Layout d):Formula (d+1):=.bit (cellT a.ranks.up (next a.vars).up a.vars.up (idx d))
def predicate (a:Layout d) (f:Term (d+1)):Family (d+1):=(selectBit a).source f
def program (F:Family (d+1)) (a:Layout d) (b live:Term d):Family d:=PermissionExposedParameterField.program F a.vars b live (predicate a)
def prepare (a:Layout d) (b:Term d):Family d:=PermissionExposedParameterField.capture a.vars b (predicate a)

theorem run {n:ℕ} (G:CNF (Fin n)) (F:Family (d+1)) (a:Layout d) (b live:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (h:Ready G a v m) (room:a.end_.eval v≤b.eval v):
    let q:=rows 0 m ((prepare a b).rows v)
    agree (b.eval v) q m ∧ agree (live.eval v+1) (rows 0 m ((program F a b live).rows v))
      (rows 0 q (F.rows (extend v (Fintype.card (Used G))))):=by
  let x:=Fintype.card (Used G)
  have inside:x≤a.vars.eval v:=by rw [h.vars];simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v:Fin n=>v∈Set.range (owner G))
  apply PermissionExposedParameterField.run F a.vars b live (predicate a) v m (a.end_.eval v) x room inside
  intro j hj
  let z:=extend v j
  let K:=a.end_.eval v
  let f:=flag (PermissionExposedParameterField.writer a.vars b) (PermissionExposedParameterField.size a.vars)
    (PermissionExposedParameterField.limit a.vars b)
  have lv (t:Term d):t.up.eval z=t.eval v:=Term.lifted ..
  have ix:(idx d).eval z=j:=idx_eval ..
  have next_:(next a.vars).eval v=n+1:=by change a.vars.eval v+1=n+1;rw [h.vars]
  let at_:=cellT a.ranks.up (next a.vars).up a.vars.up (idx d)
  have addr:at_.eval z=spot (a.ranks.eval v) (n+1) n j:=by rw [located,lv,lv,lv,ix,next_,h.vars]
  have small:j≤n:=by change j<a.vars.eval v+1 at hj;rw [h.vars] at hj;omega
  have safe:at_.eval z<K:=by
    rw [addr];apply LT.lt.trans_le _ h.bank
    simpa only [spot,Nat.one_mul] using Cuboid.inside (a.ranks.eval v) (n+1) 1 (n+1) n 0 j (by omega) (by decide) (by omega)
  have yes:Means (selectBit a) z m K (x=j):=by
    apply read_ _ z m K safe
    rw [addr,h.ranks _ le_rfl _ small,PermissionExposedCompactRank.size,decide_eq_true_eq];exact eq_comm
  have reachable:K≤f.up.eval z:=by
    rw [lv];apply LE.le.trans _ (NativeFieldChoice.live_bound _ _ _ _).le
    change K≤b.eval v+(PermissionExposedParameterField.size a.vars).eval v;exact room.trans (Nat.le_add_right ..)
  exact PermissionExposedRowLocation.checked _ f.up K z m yes reachable

#print axioms run
end Paper7.PermissionExposedUsedRun
