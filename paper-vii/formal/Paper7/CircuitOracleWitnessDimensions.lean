import Paper7.CircuitOracleWitnessSource
import Paper7.CircuitOracleQuerySegmentGrid

namespace Paper7.CircuitLanguages.Relativized.WitnessSource
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Gates Counter.MarkScan CompactWords CompactMemory
open PermissionUniversalPascal

theorem primary_field (c : Circuit w):let B:=CircuitEncoding.Code.width w c.gates
    num (CompactWords.memory (entries c)) (B+1) B=w:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let rest:=CircuitEncoding.Code.field B c.gates++(File.records B c.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address c.output))
  have eq:(entries c).map Prod.snd=Fields.unary B++(CircuitEncoding.Code.field B w++rest):=original_bytes c
  have h:=numeric_field _ _ _ B w (by have:=CircuitEncoding.Code.room w c.gates;dsimp [B];omega) eq
  simpa only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton] using h

def widthTest (N b q : Term d):Formula d:=equalPublic N (b.plus (.constant 1)) b q
def lengthTest (N w s : Term d):Formula d:=
  .branch (((s.times (.constant 3)).plus w).plus (.constant 1)) N (.fixed true) (.fixed false)

theorem width_value (c : Circuit w) (N b q : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (H:InputState c (N.eval v) m)
    (bb:b.eval v=CircuitEncoding.Code.width w c.gates) (range:q.eval v≤N.eval v):
    (widthTest N b q).value v m=true↔q.eval v=w:=by
  have h:=H.bounds.1
  have yes:=public_iff H.memory_ (b.plus (.constant 1)) b q (bb ▸ h) range (by
    simp only [Term.plus,Term.eval,Bin.eval,bb,flagBase];omega)
  rw [show (b.plus (.constant 1)).eval v=b.eval v+1 from rfl,bb,primary_field] at yes
  exact yes.trans eq_comm

theorem length_value (N w s : Term d) (v : Fin d→ℕ) (m : ℤ→Bool):
    (lengthTest N w s).value v m=true↔3*s.eval v+w.eval v+1=N.eval v:=by
  rw [lengthTest,UniformTableau.branch_value]
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value]
  rw [Nat.mul_comm (s.eval v) 3]
  split <;>simp_all [Formula.value,Formula.tree,Expr.value]

def finish (N b : Term k) (F : Formula (k+2)):Formula k:=
  pick N (widthTest N.up b.up (index_ k)) (pick N.up
    (lengthTest N.up.up (index_ k).up (index_ (k+1))) F)
def resolve (N : Term d) (F : Formula (d+5)):Formula d:=
  CompactMemory.frame N (finish N.up.up.up (index_ d).up.up F)

theorem finished (c : Circuit w) (N b : Term k) (F : Formula (k+2)) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (bb:b.eval v=CircuitEncoding.Code.width w c.gates)
    (real_:N.eval v=3*(File.write c).length+w+1):
    (finish N b F).value v m=F.value (extend (extend v w) (File.write c).length) m:=by
  let s:=(File.write c).length
  have first (j : ℕ) (within:j≤N.eval v):(widthTest N.up b.up (index_ k)).value (extend v j) m=true↔j=w:=by
    have H':InputState c (N.up.eval (extend v j)) m:=by simpa only [Term.lifted] using H
    have g:=width_value c N.up b.up (index_ k) (extend v j) m H' (by rw [Term.lifted];exact bb)
      (by simpa only [index_,Term.eval,extend,Fin.lastCases_last,Term.lifted] using within)
    simpa only [index_,Term.eval,extend,Fin.lastCases_last] using g
  have next (j : ℕ) (_:j≤N.up.eval (extend v w)):
      (lengthTest N.up.up (index_ k).up (index_ (k+1))).value (extend (extend v w) j) m=true↔j=s:=by
    rw [length_value]
    simp only [Term.lifted,index_,Term.eval,extend,Fin.lastCases_last]
    dsimp [s];omega
  rw [finish,pick_value N _ _ v m w (by omega) first,pick_value N.up _ _ (extend v w) m s (by rw [Term.lifted];dsimp [s];omega) next]

theorem resolved (c : Circuit w) (N : Term d) (F : Formula (d+5)) (v : Fin d→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (real_:N.eval v=3*(File.write c).length+w+1):
    let z:=extend (extend (extend v (CircuitEncoding.Code.width w c.gates)) c.gates) (names c).length
    (resolve N F).value v m=F.value (extend (extend z w) (File.write c).length) m:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let z:=extend (extend (extend v B) c.gates) (names c).length
  have size_:N.up.up.up.eval z=N.eval v:=by simp only [z,Term.lifted]
  rw [resolve,chosen c N _ v m H]
  exact finished c N.up.up.up (index_ d).up.up F z m (size_ ▸ H)
    (by simp [z,Term.lifted,index_,Term.eval,extend,B]) (size_.trans real_)

end Paper7.CircuitLanguages.Relativized.WitnessSource
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSource.resolved


