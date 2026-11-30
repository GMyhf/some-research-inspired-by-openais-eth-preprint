import Paper7.QuantumGateRecordBytes
import Paper7.QuantumBareParameters
import Paper7.NativePaddedParameter

/-! A real fixed family parses a selected original gate into three
loop registers. The continuation reads the original gate file and any
unchanged surrounding RAM, even if it subsequently overwrites them. -/
namespace Paper7.QuantumGateRegister
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation ResidueSlices
def base (n b j:Term k):Term k:=(((Term.constant 3).times n).plus (.constant 1)).plus
  (j.times ((Term.constant 4).plus ((Term.constant 2).times b)))
def prep (F:Family (k+3)) (n b j keep:Term k):Family k:=
  let s:=base n b j;let a:=s.plus (.constant 4);let c:=a.plus b
  let third:=NativePaddedParameter.code F n.up.up c.up.up b.up.up keep.up.up
  let second:=NativePaddedParameter.code third n.up a.up b.up keep.up
  NativePaddedParameter.code second (.constant 15) s (.constant 4) keep
theorem parsed (F:Family (k+3)) (n b j keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g:Gate N)
    (A:n.eval v=N) (B:b.eval v=N.size)
    (data_:let s:=start N (j.eval v);number m s 4=tag g ∧ number m (s+4) N.size=left g ∧ number m (s+4+N.size) N.size=right g):
    agree (keep.eval v) (rows 0 m ((prep F n b j keep).rows v)) (rows 0 m (F.rows (extend (extend (extend v (tag g)) (left g)) (right g)))):=by
  let s:=base n b j;let a:=s.plus (.constant 4);let c:=a.plus b
  let third:=NativePaddedParameter.code F n.up.up c.up.up b.up.up keep.up.up
  let second:=NativePaddedParameter.code third n.up a.up b.up keep.up
  let v1:=extend v (tag g);let v2:=extend v1 (left g)
  obtain ⟨r0,r1,r2⟩:=ranges g
  have sv:s.eval v=start N (j.eval v):=by simp only [s,base,QuantumGateBytes.start,Term.plus,Term.eval,Bin.eval,Term.times_value,A,B]
  have av:a.eval v=start N (j.eval v)+4:=congrArg (·+4) sv
  have cv:c.eval v=start N (j.eval v)+4+N.size:=by change a.eval v+b.eval v=_;rw [av,B]
  have e0:=NativePaddedParameter.selected second (.constant 15) s (.constant 4) keep v m (tag g)
    (by change tag g≤15;omega) (by change number m (s.eval v) 4=_;rw [sv];exact data_.1)
  have e1:=NativePaddedParameter.selected third n.up a.up b.up keep.up v1 m (left g)
    (by rw [Term.lifted,A];exact r1.le) (by rw [Term.lifted,Term.lifted,av,B];exact data_.2.1)
  have e2:=NativePaddedParameter.selected F n.up.up c.up.up b.up.up keep.up.up v2 m (right g)
    (by rw [Term.lifted,Term.lifted,A];exact r2.le) (by rw [Term.lifted,Term.lifted,Term.lifted,Term.lifted,cv,B];exact data_.2.2)
  have h0:=NativeFieldChoice.live_bound second (NativePaddedParameter.count (.constant 15)) keep v
  have h1:=NativeFieldChoice.live_bound third (NativePaddedParameter.count n.up) keep.up v1
  have h2:=NativeFieldChoice.live_bound F (NativePaddedParameter.count n.up.up) keep.up.up v2
  rw [Term.lifted] at h1;rw [Term.lifted,Term.lifted] at h2
  intro u hu;exact (e0 u (hu.trans h0)).trans ((e1 u (hu.trans h1)).trans (e2 u (hu.trans h2)))
#print axioms parsed
end Paper7.QuantumGateRegister
