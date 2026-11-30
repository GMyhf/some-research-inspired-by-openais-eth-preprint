import Paper7.CircuitOracleCompactOutputRows

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory PermissionUniversalPascal Gates Counter.MarkScan

theorem original_value (c : Circuit w) (N r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (realSize:N.eval v=3*(entries c).length):
    (originalSlot N r j).see v m=record c (bits (N.eval v)) (r.eval v) (j.eval v):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let W:=extend (extend (extend v B) c.gates) (names c).length
  let b:=(index_ k).up.up
  let g:=(index_ (k+1)).up
  let u:=index_ (k+2)
  let s:=rowSlot N.up.up.up r.up.up.up j.up.up.up b g u
  change (if (frame N s.mask).value v m then some ((frame N s.data).value v m) else none)=_
  rw [chosen c N s.mask v m H,chosen c N s.data v m H]
  change s.see W m=_
  have lift_ (q : Term k):q.up.up.up.eval W=q.eval v:=by simp only [W,Term.lifted]
  have bh:b.eval W=B:=by dsimp [b,W];rw [Term.lifted,Term.lifted];simp [index_,Term.eval,extend]
  have gh:g.eval W=c.gates:=by dsimp only [g,W];rw [Term.lifted];simp [index_,Term.eval,extend]
  have uh:u.eval W=(names c).length:=by simp [u,W,index_,Term.eval,extend]
  have S:InputState c (N.up.up.up.eval W) m:=(lift_ N) ▸ H
  have val_:=row_value c N.up.up.up r.up.up.up j.up.up.up b g u W m S ((lift_ N).trans realSize) bh gh uh
  simpa only [s,lift_] using val_

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.original_value

