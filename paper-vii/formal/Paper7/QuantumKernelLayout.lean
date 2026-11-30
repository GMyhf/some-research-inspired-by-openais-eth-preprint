import Paper7.QuantumKernelMedia
import Paper7.QuantumKernelWindows

/-! Read the actual sizes measured from the local request. Lift the same
addresses through bounded gate/date/wire scans without circular input. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumKernelLayout
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest QuantumLocalArchive
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativePhysicalSlots.Stream
abbrev Params (k:ℕ):=Fin 10→Term k
def vars:Params 10:=Term.var
def up (P:Params k):Params (k+1):=fun j=>(P j).up
def Valid (q:Query s) (P:Params k) (v:Fin k→ℕ):Prop:=∀j,(P j).eval v=q.env j
theorem initial (q:Query s):Valid q vars q.env:=fun _=>rfl
theorem more (q:Query s) {P:Params k} {v:Fin k→ℕ} (base:Valid q P v) (d:ℕ):Valid q (up P) (extend v d):=by
  intro j;exact (Term.lifted ..).trans (base j)
def spin (P:Params k):=(P 4).plus (P 1)
def mat (P:Params k):=(spin P).plus (P 5)
def gate (P:Params k):=(mat P).plus (P 6)
def cap (P:Params k):=(gate P).plus (P 9)
def E0 (P:Params k):=(Term.constant 4).times (P 2)
def V0 (P:Params k):=((Term.constant 3).times (P 2)).plus (P 1)
def ports (P:Params k) (bra:Bool):=(spin P).plus (if bra then E0 P else .constant 0)
def xb (P:Params k):=(P 1).plus (.constant 1)
def zb (P:Params k):=((Term.constant 2).times (P 1)).plus (.constant 1)
def W (P:Params k):=QuantumMatrixPass.W (P 0)
def cost (P:Params k):=((((P 0).plus (P 1)).plus (P 2)).plus (W P)).plus (.constant 2)
theorem spin_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(spin P).eval v=q.pSpin:=by
  change (P 4).eval v+(P 1).eval v=_;rw [h 4,h 1];rfl
theorem mat_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(mat P).eval v=q.pMat:=by
  change (spin P).eval v+(P 5).eval v=_;rw [spin_ q P v h,h 5];rfl
theorem gate_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(gate P).eval v=q.pGate:=by
  change (mat P).eval v+(P 6).eval v=_;rw [mat_ q P v h,h 6];rfl
theorem cap_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(cap P).eval v=q.medium.length:=by
  change (gate P).eval v+(P 9).eval v=_;rw [gate_ q P v h,h 9,medium_size];rfl
theorem E0_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(E0 P).eval v=base q.i.gs:=by
  rw [E0,Term.times_value,h 2];rfl
theorem V0_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):(V0 P).eval v=(list_ q.i.gs q.i.x q.i.z).length:=by
  change ((Term.constant 3).times (P 2)).eval v+(P 1).eval v=_;rw [Term.times_value,h 2,h 1]
  change 3*stages q.i.gs+q.i.n=_;exact (QuantumRawEdgeRows.count_ ..).symm
theorem ports_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (bra:Bool) (h:Valid q P v):
    (ports P bra).eval v=q.pSpin+offset bra (base q.i.gs):=by
  cases bra <;>simp only [ports,Term.plus,Term.eval,Bin.eval,Bool.false_eq_true,↓reduceIte,offset,spin_ q P v h,E0_ q P v h]
theorem basis_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):
    (xb P).eval v=q.i.n+1 ∧ (zb P).eval v=2*q.i.n+1:=by
  simp only [xb,zb,Term.plus,Term.times_value,Term.eval,Bin.eval,h 1];exact ⟨rfl,rfl⟩
theorem budget (q:Query s) (P:Params k) (v:Fin k→ℕ) (h:Valid q P v):
    let U:=(cost P).eval v;QuantumMatrixPass.width (length q.i)<U ∧ length q.i<U ∧ q.i.n<U ∧ stages q.i.gs<U:=by
  have w:(W P).eval v=QuantumMatrixPass.width (length q.i):=by change 2*((P 0).eval v+1)+3=_;rw [h 0];rfl
  have U:(cost P).eval v=length q.i+q.i.n+stages q.i.gs+QuantumMatrixPass.width (length q.i)+2:=by
    change (P 0).eval v+(P 1).eval v+(P 2).eval v+(W P).eval v+2=_
    rw [h 0,h 1,h 2,w];rfl
  dsimp only;rw [U]
  omega
#print axioms budget
end Paper7.QuantumKernelLayout
end
