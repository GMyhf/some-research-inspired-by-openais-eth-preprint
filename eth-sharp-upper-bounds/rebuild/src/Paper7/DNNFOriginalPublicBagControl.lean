import Paper7.DNNFOriginalPublicInsertionCode
import Paper7.WordMultiTapeCounterSubtract

/-! Each outer iteration moves back one physically encoded source word
and invokes the complete insertion program. The source, row memory and
append stream stay on their original tapes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def regs (cursor slot carry t a w n : ℕ) : Fin 9→ℕ:=![cursor,slot,carry,t,a,w,n,0,0]
def record (cursor slot carry t a w n : ℕ) (out : List RecordSource.Sym):=pack (regs cursor slot carry t a w n) (emptyStore (h := 23) out)
def args : Fin 7→Expr 9:=![.shift 1 0,.shift 2 0,.shift 3 0,.shift 4 0,.shift 5 0,.literal 0,.shift 0 0]
def placements:=padded args 15
def adjust : Stmt RecordSource.Sym 9:=.seq (subtractWord 4 0 7 8) (.dec 6)
def core : Stmt RecordSource.Sym 33:=.seq (Stmt.Placement.rename (parentBank 9 23) adjust) (invoke InsertCode.generate placements)
def job (t a w : ℕ):=10*a+5+(overhead 23 t 1+InsertCode.cost t a w)

theorem shape : ∀i,(placements i).offset≤1 ∧ (placements i).terms.length≤1:=by
  apply Call.padded_size
  intro i;fin_cases i <;> decide

theorem parameters (x slot carry t a w n : ℕ) :
    (fun i=>(args i).value (regs x slot carry t a w n))=InsertCode.regs x slot carry t a w:=by
  funext i;fin_cases i <;> simp [args,regs,Expr.shift,Expr.literal,Expr.value,InsertCode.regs]

theorem adjusted (x slot carry t a w n : ℕ) (out : List RecordSource.Sym) :
    Does adjust ⟨regs (x+(a+1)) slot carry t a w (n+1),out⟩ (10*a+5) ⟨regs x slot carry t a w n,out⟩:=by
  let S : Store RecordSource.Sym 9:=⟨regs (x+(a+1)) slot carry t a w (n+1),out⟩
  let A:=S.set 0 x
  have h : Does (subtractWord 4 0 7 8) S (10*a+4) A:=by
    have z:=subtracted S 4 0 7 8 (by decide) (by decide) (by decide) (by decide) rfl rfl
    change Does _ _ _ (S.set 0 ((x+(a+1))-(a+1))) at z
    simpa only [Nat.add_sub_cancel] using z
  have next : A.set 6 (A.reg 6-1)=⟨regs x slot carry t a w n,out⟩:=by
    ext i
    · fin_cases i <;> simp [A,S,regs,Store.set,update]
    · rfl
  have last_ : Does (.dec 6) A 1 (A.set 6 (A.reg 6-1)):=Does.dec ..
  simpa only [adjust,next,show 10*a+4+1=10*a+5 from by omega] using Does.seq h last_

theorem once (x slot carry t a w n : ℕ) (out : List RecordSource.Sym) (field : x+a≤slot)
    (space : location slot a w≤carry) (room : carry+a+1≤t) (remain : n≤t) :
    ∃u,u≤job t a w ∧ Does core (record (x+(a+1)) slot carry t a w (n+1) out) u
      (record x slot carry t a w n (out++Compare.file (insertion slot carry t a w x))) := by
  let p:=regs x slot carry t a w n
  let target:=out++Compare.file (insertion slot carry t a w x)
  let dest:=SweepControl.record (location slot a w) carry t a 0 target
  have small : slot≤carry:=(Nat.le_add_right _ _).trans space
  have mult:=Nat.mul_le_mul_left w (show 1≤a+1 from by omega)
  simp only [Nat.mul_one] at mult
  have fits : w≤t:=by unfold location at space;omega
  obtain ⟨f,hf,run_⟩:=InsertCode.inserts x slot carry t a w out field space room
  have match_ : Does InsertCode.generate (loadedStore p placements out) f dest:=by
    rw [placements,padded_start,parameters];exact run_
  have upper (i : Fin 9) : p i≤t:=by fin_cases i <;> simp [p,regs] <;> omega
  have ret : ∀i,dest.reg i≤t:=pack_limit _ _ 15 t (fun i=>by fin_cases i <;> simp [SweepControl.regs] <;> omega)
  obtain ⟨u,hu,ran⟩:=invocation InsertCode.generate placements p out dest f t 1 match_ upper ret shape
  exact ⟨_,Nat.add_le_add_left (hu.trans (Nat.add_le_add_left hf _)) _,Does.seq (parent_run 23 (adjusted x slot carry t a w n out)) ran⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl.once
