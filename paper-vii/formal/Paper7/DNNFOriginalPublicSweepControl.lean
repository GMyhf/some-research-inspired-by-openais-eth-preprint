import Paper7.DNNFOriginalPublicBankStageCode
import Paper7.WordMultiTapeParentCalls

/-! A fixed parent program invokes the entire sorting cell in a local
register bank, then advances the slot pointer by the runtime word width.
The address increment is copied with a real scratch tape. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SweepControl
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def regs (slot carry t a n : ℕ) : Fin 7→ℕ:=![slot,carry,t,a,n,0,0]
def record (slot carry t a n : ℕ) (out : List RecordSource.Sym) := pack (regs slot carry t a n) (emptyStore (h := 15) out)
def args : Fin 15→Expr 7:=![.shift 1 1,.shift 0 1,.shift 1 0,.shift 0 0,.shift 2 0,.shift 3 0,
  .literal 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0]
def adjust : Stmt RecordSource.Sym 7:=.seq (copyAdd 3 0 5) (.seq (.inc 0) (.dec 4))
def core : Stmt RecordSource.Sym 23:=.seq (invoke Writer.kernel args) (Placement.rename (parentBank 7 15) adjust)
def job (t a : ℕ):=overhead 15 t 1+Writer.price t a+(7*a+4)

theorem shape (i : Fin 15) : (args i).offset≤1 ∧ (args i).terms.length≤1:=by fin_cases i <;> decide

theorem parameters (slot carry t a n : ℕ) (out : List RecordSource.Sym) :
    loadedStore (regs slot carry t a n) args out=Cell.Hardware.bank (carry+1) (slot+1) carry slot t a out:=by
  ext i
  · fin_cases i <;> simp [loadedStore,regs,args,Expr.shift,Expr.literal,Expr.value,Cell.Hardware.bank,pack,Stmt.Placement.fill,localBank,backing,
      Cell.Hardware.parameters,emptyStore,Nat.add_comm]
  · rfl

theorem adjusted (slot carry t a n : ℕ) (out : List RecordSource.Sym) :
    Does adjust ⟨regs slot carry t a (n+1),out⟩ (7*a+4) ⟨regs (slot+(a+1)) carry t a n,out⟩ := by
  let S : Store RecordSource.Sym 7:=⟨regs slot carry t a (n+1),out⟩
  let A:=S.set 0 (slot+a)
  let B:=A.set 0 (slot+a+1)
  have c : Does (copyAdd 3 0 5) S (7*a+2) A:=copied _ _ _ _ (by decide) (by decide) (by decide) rfl
  have d : Does (.inc 0) A 1 B:=Does.inc .. 
  have e : Does (.dec 4) B 1 (B.set 4 (B.reg 4-1)):=Does.dec ..
  have last_ : B.set 4 (B.reg 4-1)=⟨regs (slot+(a+1)) carry t a n,out⟩:=by
    ext j
    · fin_cases j <;> simp [S,A,B,Store.set,update,regs,Nat.add_assoc]
    · rfl
  simpa only [adjust,last_,show 7*a+2+(1+1)=7*a+4 from by omega] using Does.seq c (Does.seq d e)

theorem once (slot carry t a n : ℕ) (out : List RecordSource.Sym) (sep : slot+a+1≤carry) (fit : carry+a+1≤t) (remain : n+1≤t) :
    ∃u,u≤job t a ∧ Does core (record slot carry t a (n+1) out) u (record (slot+(a+1)) carry t a n (out++Compare.file (stepRows slot carry t a))) := by
  let p:=regs slot carry t a (n+1)
  let done_:=out++Compare.file (stepRows slot carry t a)
  let dest:=Cell.Hardware.bank (carry+1) (slot+1) carry slot t a done_
  obtain ⟨v,hv,cell⟩:=Writer.step slot carry t a out sep fit
  have matched : Does Writer.kernel (loadedStore p args out) v dest:=by rw [parameters];exact cell
  have ps (i : Fin 7) : p i≤t:=by fin_cases i <;> simp [p,regs] <;> omega
  have endRegs (i : Fin 15) : dest.reg i≤t:=by
    have same:=congrArg (fun s=>s.reg i) (parameters slot carry t a (n+1) done_)
    change (args i).value p=dest.reg i at same
    rw [←same]
    fin_cases i <;> simp [args,Expr.shift,Expr.literal,Expr.value,p,regs] <;> omega
  obtain ⟨u,hu,run_⟩:=invocation Writer.kernel args p out dest v t 1 matched ps endRegs shape
  have extra:=parent_run 15 (adjusted slot carry t a n done_)
  exact ⟨_,Nat.add_le_add_right (hu.trans (Nat.add_le_add_left hv _)) _,Does.seq run_ extra⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SweepControl
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SweepControl.once
