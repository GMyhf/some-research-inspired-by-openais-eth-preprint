import Paper7.WordMultiTapeCounterRows

/-! Finite relative-address templates for Boolean rows. A record uses the
current unary value of a designated register plus a fixed nonnegative
offset. Both parts, the opcode and the delimiter are physically printed. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Offset
open RecordSource

structure Address (k : ℕ) where
  base : Fin k
  offset : ℕ

def Address.value (p : Address k) (regs : Fin k→ℕ) := regs p.base+p.offset

structure Operand (k : ℕ) where
  addr : Address k
  op : Guarded.Cmd

def suffix (op : Guarded.Cmd) : ℕ→Stmt Sym k
  | 0=>.emit (.call op)
  | n+1=>.seq (.emit .tick) (suffix op n)

theorem suffix_run (s : Store Sym k) (op : Guarded.Cmd) (n : ℕ) :
    Does (suffix op n) s (n+1) {s with out:=s.out++List.replicate n .tick++[.call op]} := by
  induction n generalizing s with
  | zero=>simpa [suffix] using Does.emit s (.call op)
  | succ n ih=>
    let S:Store Sym k:={s with out:=s.out++[.tick]}
    have a : Does (.emit .tick) s 1 S:=Does.emit .. 
    have p:=Does.seq a (ih S)
    have fee : 1+(n+1)=n+1+1:=by omega
    simpa [suffix,S,fee,List.replicate_succ,List.append_assoc] using p

def write (d q : Fin k) (r : Operand k) : Stmt Sym k :=
  .seq (.emit .begin) (.seq (emitKept r.addr.base d q .tick) (suffix r.op r.addr.offset))

def fee (regs : Fin k→ℕ) (r : Operand k) := 10*regs r.addr.base+r.addr.offset+5
def atRegs (regs : Fin k→ℕ) (r : Operand k) : Fetch := ⟨r.addr.value regs,r.op⟩

theorem write_run (s : Store Sym k) (d q : Fin k) (r : Operand k) (hd : r.addr.base≠d)
    (hq : r.addr.base≠q) (dq : d≠q) (zd : s.reg d=0) (zq : s.reg q=0) :
    Does (write d q r) s (fee s.reg r) {s with out:=s.out++record (atRegs s.reg r)} := by
  let S:Store Sym k:={s with out:=s.out++[.begin]}
  let T:Store Sym k:={S with out:=S.out++List.replicate (s.reg r.addr.base) .tick}
  have a : Does (.emit .begin) s 1 S:=Does.emit ..
  have b : Does (emitKept r.addr.base d q .tick) S (10*s.reg r.addr.base+3) T:=kept S _ d q _ hd hq dq zd zq
  have path:=Does.seq a (Does.seq b (suffix_run T r.op r.addr.offset))
  have cost : 1+(10*s.reg r.addr.base+3+(r.addr.offset+1))=fee s.reg r:=by unfold fee;omega
  simpa only [write,cost,T,S,atRegs,record,Address.value,List.replicate_add,List.append_assoc,List.cons_append,List.nil_append] using path

def program (d q : Fin k) : List (Operand k)→Stmt Sym k
  | []=>.skip
  | r::rs=>.seq (write d q r) (program d q rs)

def cost (regs : Fin k→ℕ) (rs : List (Operand k)) := (rs.map (fee regs)).sum+1

theorem program_run (s : Store Sym k) (d q : Fin k) (rs : List (Operand k))
    (dq : d≠q) (zd : s.reg d=0) (zq : s.reg q=0) (clean : ∀r∈rs,r.addr.base≠d ∧ r.addr.base≠q) :
    Does (program d q rs) s (cost s.reg rs) {s with out:=s.out++file (rs.map (atRegs s.reg))} := by
  induction rs generalizing s with
  | nil=>simpa [program,cost,file] using Does.skip s
  | cons r rs ih=>
    let T:Store Sym k:={s with out:=s.out++record (atRegs s.reg r)}
    have A : Does (write d q r) s (fee s.reg r) T:=write_run s d q r (clean _ List.mem_cons_self).1 (clean _ List.mem_cons_self).2 dq zd zq
    have B:=ih T zd zq (fun b h=>clean b (List.mem_cons_of_mem _ h))
    have price : fee s.reg r+cost T.reg rs=cost s.reg (r::rs):=by simp [cost,T,Nat.add_assoc]
    simpa only [program,price,T,List.map_cons,file,List.flatMap_cons,List.append_assoc] using Does.seq A B

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Offset
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Offset.program_run
