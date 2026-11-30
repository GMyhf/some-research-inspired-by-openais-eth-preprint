import Paper7.QuantumEndpointChoiceScan
import Paper7.QuantumEndpointDigits

/-! From a double-gate ordinal the program actually scans source
dates and wires. For every valid port, exactly the real numerical
right endpoint satisfies the test. In particular a terminal segment
with the largest wire name is retained. -/
namespace Paper7.QuantumEndpointScan
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumIncidenceBank QuantumEndpointFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open PermissionBarePhysicalField
def find_ (l n g r c:Term k) (s out:Bool):Rel k:=if out then
  .ex l (.and (rank l.up index r.up) (.ex n.up (.and (markP l.up.up index.up index s) (line l.up.up index.up index g.up.up c.up.up))))
  else same c (label r s)
theorem find_ok {gs:List (Gate n)} (l N G R C:Term k) (s out:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (top:ℕ)
    (data_:Ready gs (l.eval v) top m) (r:Fin (stages gs)) (sizeN:N.eval v=n) (sizeG:G.eval v=stages gs) (idx:R.eval v=r.val)
    (x z:Basis n):
    (find_ l N G R C s out).holds v m top ↔ C.eval v=(endpoint gs x z false (edge gs r s out)).val:=by
  rw [←endpoint_iff]
  cases out with
  | false=>
    simp only [find_,same,Rel.holds,Test.holds,criterion,Bool.false_eq_true,↓reduceIte,label,triple,slot,Term.plus,Term.times_value,Term.eval,Bin.eval,idx]
  | true=>
    have rmax:r.val≤l.eval v:=r.isLt.le.trans ((stages_le gs).trans data_.count)
    have row (t:ℕ) (tt:t<l.eval v):
        (rank l.up index R.up).holds (extend v t) m top↔stages (gs.take t)=r.val:=by
      have A:Ready gs (l.up.eval (extend v t)) top m:=by rwa [Term.lifted]
      have h:=rank_ok l.up index R.up (extend v t) m top A (by rw [index_value,Term.lifted];exact tt.le) (by rw [Term.lifted,Term.lifted,idx];exact rmax)
      simpa only [Term.lifted,index_value,idx,eq_comm] using h
    have cells (t:ℕ) (tt:t<l.eval v) (i:Fin n):
        let a:=extend (extend v t) i.val
        ((markP l.up.up index.up index s).holds a m top ∧ (line l.up.up index.up index G.up.up C.up.up).holds a m top) ↔
          mark gs t s i.val=true ∧ Choice gs t i (C.eval v):=by
      let a:=extend (extend v t) i.val
      have A:Ready gs (l.up.up.eval a) top m:=by simpa only [a,Term.lifted] using data_
      have pos:index.up.eval a<l.up.up.eval a:=by simpa only [a,Term.lifted,index_value] using tt
      have z1:=mark_ok l.up.up index.up index s a m top A pos i (index_value ..)
      have z2:=line_ l.up.up index.up index G.up.up C.up.up a m top A i (index_value ..) (by simpa only [a,Term.lifted] using sizeG)
      simpa only [a,Term.lifted,index_value] using and_congr z1 z2
    change (∃t<l.eval v,_ ∧ ∃i<N.up.eval (extend v t),_ ∧ _)↔∃t,∃i:Fin n,mark gs t s i.val=true ∧ stages (gs.take t)=r.val ∧ Choice gs t i (C.eval v)
    simp only [Term.lifted,sizeN];constructor
    · rintro ⟨t,ht,ra,i,hi,live⟩
      let j:Fin n:=⟨i,hi⟩;obtain ⟨yes_,end_⟩:=(cells t ht j).mp live
      exact ⟨t,j,yes_,(row _ ht).mp ra,end_⟩
    · rintro ⟨t,i,yes_,ra,end_⟩
      have ht: t<l.eval v:=(active_lt gs t i ⟨s,yes_⟩).trans_le data_.count
      exact ⟨t,ht,(row _ ht).mpr ra,i.val,i.isLt,(cells t ht i).mpr ⟨yes_,end_⟩⟩
#print axioms find_ok
end Paper7.QuantumEndpointScan
