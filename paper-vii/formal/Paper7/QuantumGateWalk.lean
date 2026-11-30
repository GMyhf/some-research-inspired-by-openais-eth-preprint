import Paper7.QuantumGateRegister
import Paper7.NativeFamilyAddressBounds

/-! The physical scan decides whether a complete record remains by
its measured end address. The gate byte fields still have their
original values whenever the source prefix is kept unchanged. -/
namespace Paper7.QuantumGateWalk
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation ResidueSlices
def parameters (L n b:ℕ):Fin 3→ℕ:=![L,n,b]
def regs (v:Fin 3→ℕ) (i:ℕ) (g:Gate n):Fin 7→ℕ:=extend (extend (extend (extend v i) (tag g)) (left g)) (right g)
def lenT:Term 3:=.var 0
def nT:Term 3:=.var 1
def bT:Term 3:=.var 2
def cursor:Term 4:=index 3
def end_ (n b j:Term k):Term k:=QuantumGateRegister.base n b (j.plus (.constant 1))
def pass (F:Family 7) (cap:Term 3):Family 4:=
  .branch ((end_ nT.up bT.up cursor).minus lenT.up) (.constant 0)
    (QuantumGateRegister.prep F nT.up bT.up cursor cap.up) .empty
def scan (F:Family 7) (cap:Term 3):Family 3:=.each lenT (pass F cap)
theorem end_eq (gs:List (Gate n)) (x z:Basis n) (i:ℕ):
    let L:=(write gs x z).length;let v:=parameters L n n.size;let u:=extend v i
    ((end_ nT.up bT.up cursor).minus lenT.up).eval u=0 ↔ i<gs.length:=by
  let L:=(write gs x z).length;let v:=parameters L n n.size
  have tt:(end_ nT.up bT.up cursor).eval (extend v i)=3*n+1+(i+1)*(4+2*n.size):=by
    simp only [end_,QuantumGateRegister.base,cursor,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index,extend,Fin.lastCases_last];rfl
  change (end_ nT.up bT.up cursor).eval (extend v i)-lenT.up.eval (extend v i)=0 ↔ _
  rw [tt,Term.lifted];change 3*n+1+(i+1)*(4+2*n.size)-(write gs x z).length=0 ↔ _
  rw [length_,Nat.sub_eq_zero_iff_le,Nat.add_le_add_iff_left]
  exact Nat.mul_le_mul_right_iff (by omega)
theorem independent (a k K:ℕ) (m q:ℤ→Bool) (same:agree K m q) (lim:a+k≤K):
    number m a k=number q a k:=by
  apply congrArg FiniteThreshold.number;funext i;exact same (a+i.val) (by omega)
theorem stored (gs:List (Gate n)) (x z:Basis n) (j:Fin gs.length) (m:ℤ→Bool)
    (sourced:agree (write gs x z).length m (memory (write gs x z))):
    let s:=QuantumGateBytes.start n j.val;let g:=gs[j.val]
    number m s 4=tag g ∧ number m (s+4) n.size=left g ∧ number m (s+4+n.size) n.size=right g:=by
  let s:=QuantumGateBytes.start n j.val;let L:=(write gs x z).length
  have room:s+4+n.size+n.size≤L:=by
    have h:=Nat.mul_le_mul_right (4+2*n.size) j.isLt
    change 3*n+1+j.val*(4+2*n.size)+4+n.size+n.size≤(write gs x z).length
    rw [length_];rw [Nat.succ_mul] at h;omega
  have g:=QuantumGateBytes.original gs x z j
  dsimp only;change number m s 4=_ ∧ number m (s+4) n.size=_ ∧ number m (s+4+n.size) n.size=_
  exact ⟨(independent _ _ L _ _ sourced (by omega)).trans g.1,(independent _ _ L _ _ sourced (by omega)).trans g.2.1,
    (independent _ _ L _ _ sourced room).trans g.2.2⟩
theorem included (F:Family 7) (cap:Term 3) (gs:List (Gate n)) (x z:Basis n) (i:ℕ) (m:ℤ→Bool)
    (sourced:agree (write gs x z).length m (memory (write gs x z))):
    let L:=(write gs x z).length;let v:=parameters L n n.size;let u:=extend v i
    agree (cap.eval v) (rows 0 m ((pass F cap).rows u))
      (rows 0 m (if h:i<gs.length then F.rows (regs v i gs[i]) else [])):=by
  let L:=(write gs x z).length;let v:=parameters L n n.size;let u:=extend v i
  dsimp only;simp only [pass,Family.rows]
  change agree (cap.eval v) (rows 0 m (if ((end_ nT.up bT.up cursor).minus lenT.up).eval u=0 then _ else _)) _
  by_cases h:i<gs.length
  · rw [if_pos ((end_eq gs x z i).mpr h),dif_pos h]
    have run_:=QuantumGateRegister.parsed F nT.up bT.up cursor cap.up u m gs[i] (by rw [Term.lifted];rfl)
      (by rw [Term.lifted];rfl) (stored gs x z ⟨i,h⟩ m sourced)
    rw [Term.lifted] at run_;exact run_
  · rw [if_neg (fun eq=>h ((end_eq gs x z i).mp eq)),dif_neg h];intro j _;rfl
#print axioms included
end Paper7.QuantumGateWalk
