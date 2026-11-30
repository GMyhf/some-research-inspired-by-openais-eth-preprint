import Paper7.PermissionFixedGateRelation
import Paper7.PermissionFixedOpcodeTable

/-! From the actual compiled Boolean formulas, append the current
gate's bit after all earlier registers and preserve the whole prefix. -/
namespace Paper7.PermissionFixedGateStep
open SharedCircuit UniversalCodec PermissionFixedOpcodeTable PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree
open CircuitLanguages.Preparation.ResidueVerdict
def dataBase (S B:Term d):=(S.plus (.constant 1)).times B
def regs (S B:Term d):=(base S B).plus ((S.plus (.constant 1)).times (limit_ S))
def tag (S B k:Term d):=(base S B).plus (k.times (limit_ S))
def dest (S B k:Term d):=(regs S B).plus k
def raw (S B K:Term d):Rel d:=PermissionFixedGateRelation.body S K (tag S B K) (dataBase S B) (regs S B)
def step (S B K:Term d):Family d:=let dst:=dest S B K;((raw S B K).compile dst).source dst
def D (s b:ℕ):=(s+1)*b
def R (s b:ℕ):=start s b+(s+1)*size s
theorem terms (S B K:Term d) (v:Fin d→ℕ):
    (dataBase S B).eval v=D (S.eval v) (B.eval v) ∧
    (regs S B).eval v=R (S.eval v) (B.eval v) ∧
    (tag S B K).eval v=start (S.eval v) (B.eval v)+K.eval v*size (S.eval v) ∧
    (dest S B K).eval v=R (S.eval v) (B.eval v)+K.eval v:=by
  have val:=PermissionFixedOpcodeTable.values S B v
  simp only [dataBase,regs,tag,dest,Term.times_value,Term.plus,Term.eval,Bin.eval,val.1,val.2,R,D,and_self]

theorem computed (S B K:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (s b k:ℕ)
    (dims:S.eval v=s ∧ B.eval v=b ∧ K.eval v=k) (g:BoolGate (Fin s) k) (hk:k<s)
    (x:Fin s→Bool) (r:Fin k→Bool) (tag_:∀c<size s,m (start s b+k*size s+c:ℕ)=decide (number (ofGate g)=c))
    (data_:∀i:Fin s,m (D s b+i.val:ℕ)=x i)
    (previous:∀j:Fin k,m (R s b+(k-1-j.val):ℕ)=r j):
    let out:=rows 0 m ((step S B K).rows v)
    out (R s b+k:ℕ)=g.interpret x r ∧ agree (R s b+k) out m:=by
  obtain ⟨rfl,rfl,rfl⟩:=dims
  let s:=S.eval v;let b:=B.eval v;let k:=K.eval v;let end_:=R s b+k
  let f:=fun c=>decide (number (ofGate g)=c)
  obtain ⟨db,rb,tb,eb⟩:=terms S B K v
  have flagFit:start s b+k*size s+size s≤end_:=by
    have p:=Nat.mul_le_mul_right (size s) (show k+1≤s+1 by omega)
    rw [Nat.succ_mul] at p;dsimp [end_,R];omega
  have datFit:D s b+s≤end_:=by dsimp [end_,R,start,D];omega
  have resident:∀c₀:Code s k,f (number c₀)=decide (number (ofGate g)=number c₀):=fun _=>rfl
  have sel:=PermissionFixedGateRelation.gate_value S K (tag S B K) (dataBase S B) (regs S B) v m end_ hk.le
    (size s) le_rfl (tb ▸ flagFit) (db ▸ datFit) (rb ▸ le_rfl) f x r
    (by rw [tb];exact tag_) (by rw [db];exact data_) (by rw [rb];exact previous)
  have hit:((raw S B K).compile (dest S B K)).value v m=g.interpret x r:=by
    apply Bool.eq_iff_iff.mpr
    exact ((raw S B K).compiled (dest S B K) v m).2.trans ((by exact (eb ▸ sel): (raw S B K).holds v m ((dest S B K).eval v) ↔ _).trans
      (PermissionFixedGateChoice.gate_ g hk.le f resident x r))
  have out:=CircuitLanguages.Preparation.ResidueVerdict.formula ((dest S B K).eval v) ((raw S B K).compile (dest S B K)) (dest S B K) v m
    ((raw S B K).compiled (dest S B K) v m).1 le_rfl m (fun _ _=>rfl)
  rw [hit,eb] at out;exact out

#print axioms computed
end Paper7.PermissionFixedGateStep
