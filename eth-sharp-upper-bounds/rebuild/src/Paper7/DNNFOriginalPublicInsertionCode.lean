import Paper7.DNNFOriginalPublicSweepProgram
import Paper7.DNNFOriginalPublicBagSeedCode
import Paper7.DNNFOriginalPublicBagSort
import Paper7.WordMultiTapePaddedArguments

/-! One invocation receives one original name and the actual destination
geometry. It seeds the carry, physically clears its temporary source
pointer, and runs the full width-controlled slot sweep. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.InsertCode
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def regs (x slot carry t a w : ℕ) : Fin 7→ℕ:=![slot,carry,t,a,w,0,x]
def enter_ (x slot carry t a w : ℕ) (out : List RecordSource.Sym):=pack (regs x slot carry t a w) (emptyStore (h := 15) out)
def seedArgs : Fin 6→Expr 7:=![.shift 6 0,.shift 1 0,.shift 2 0,.shift 3 0,.literal 0,.literal 0]
def seedPlacements:=padded seedArgs 8
def clearSource : Stmt RecordSource.Sym 7:=clear 6
def generate : Stmt RecordSource.Sym 23:=.seq (invoke SeedCode.program seedPlacements)
  (.seq (Stmt.Placement.rename (parentBank 7 15) clearSource) SweepControl.generate)
def cost (t a w : ℕ):=overhead 15 t 1+SeedCode.cost t a+(2*t+1)+SweepControl.cost t a w

theorem seedRegs (x slot carry t a w : ℕ) :
    (fun i=>(seedArgs i).value (regs x slot carry t a w))=SeedCode.regs x carry t a:=by
  funext i;fin_cases i <;> simp [seedArgs,regs,Expr.shift,Expr.literal,Expr.value,SeedCode.regs]

theorem shape : ∀i,(seedPlacements i).offset≤1 ∧ (seedPlacements i).terms.length≤1:=by
  apply Call.padded_size
  intro i;fin_cases i <;> decide

theorem inserts (x slot carry t a w : ℕ) (out : List RecordSource.Sym) (field : x+a≤slot)
    (space : location slot a w≤carry) (room : carry+a+1≤t) :
    ∃n,n≤cost t a w ∧ Does generate (enter_ x slot carry t a w out) n
      (SweepControl.record (location slot a w) carry t a 0 (out++Compare.file (insertion slot carry t a w x))) := by
  let p:=regs x slot carry t a w
  let first:=out++Compare.file (seed x carry a)
  let seedEnd:=SeedCode.state x carry t a first
  have bankLow : slot≤carry:=(Nat.le_add_right _ _).trans space
  have mult:=Nat.mul_le_mul_left w (show 1≤a+1 from by omega)
  simp only [Nat.mul_one] at mult
  have fits : w≤t:=by unfold location at space;omega
  have parentBound (i : Fin 7) : p i≤t:=by fin_cases i <;> simp [p,regs] <;> omega
  obtain ⟨f,hf,F⟩:=SeedCode.generated x carry t a out (field.trans bankLow) room
  have matched : Does SeedCode.program (loadedStore p seedPlacements out) f seedEnd:=by
    rw [seedPlacements,padded_start,seedRegs];exact F
  have ret : ∀i,seedEnd.reg i≤t:=pack_limit _ _ 8 t (fun i=>by fin_cases i <;> simp [SeedCode.regs] <;> omega)
  obtain ⟨u,hu,ran⟩:=invocation SeedCode.program seedPlacements p out seedEnd f t 1 matched parentBound ret shape
  let S:Store RecordSource.Sym 7:=⟨p,first⟩
  have cleared_ : Does clearSource S (2*x+1) (⟨SweepControl.regs slot carry t a w,first⟩:Store RecordSource.Sym 7):=by
    have eq:S.set 6 0=⟨SweepControl.regs slot carry t a w,first⟩:=by
      ext i
      · fin_cases i <;> simp [S,p,regs,SweepControl.regs,Store.set,update]
      · rfl
    exact eq ▸ cleared S 6
  obtain ⟨z,hz,sweep_⟩:=SweepControl.run slot carry t a w first space room
  have path:=Does.seq ran (Does.seq (parent_run 15 cleared_) sweep_)
  have total : first++Compare.file (sweep carry t a w slot)=out++Compare.file (insertion slot carry t a w x):=by
    simp [first,insertion,Compare.add_file,List.append_assoc]
  rw [total] at path
  exact ⟨_,by unfold cost;omega,path⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.InsertCode
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.InsertCode.inserts
