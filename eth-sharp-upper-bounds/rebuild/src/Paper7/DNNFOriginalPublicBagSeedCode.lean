import Paper7.DNNFOriginalPublicBagSeed

/-! A fixed physical counter kernel prints the carry initializer:
the actual source mark and both copies of each source digit in the
same order as the numeric row description. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SeedCode
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call Cell

def regs (x carry t a : ℕ) : Fin 6→ℕ:=![x,carry,t,a,0,0]
def state (x carry t a : ℕ) (out : List RecordSource.Sym):=pack (regs x carry t a) (emptyStore (h := 8) out)
def flagArgs : Fin 8→Expr 6:=![.literal 0,.shift 1 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0,.literal 0]
def wordArgs : Fin 8→Expr 6:=![.shift 0 0,.shift 0 0,.shift 1 1,.shift 1 1,.shift 3 0,.literal 0,.literal 0,.literal 0]
def refs : List (RefOp 8):=gateRefs 0 0 1 Packed.Writer.lut
def flag:=requests 6 7 refs
def program : Stmt RecordSource.Sym 15:=.seq (invoke flag flagArgs) (invoke (Packed.Writer.loop 1) wordArgs)
def cost (t a : ℕ):=2*overhead 8 t 1+(3*(10*t+5)+1)+Packed.Writer.cost 1 a t

theorem fit_flags (i : Fin 8) : (flagArgs i).offset≤1 ∧ (flagArgs i).terms.length≤1:=by fin_cases i <;> decide
theorem fit_word (i : Fin 8) : (wordArgs i).offset≤1 ∧ (wordArgs i).terms.length≤1:=by fin_cases i <;> decide

theorem generated (x carry t a : ℕ) (out : List RecordSource.Sym) (src : x+a≤carry) (room : carry+a+1≤t) :
    ∃n,n≤cost t a ∧ Does program (state x carry t a out) n (state x carry t a (out++Compare.file (seed x carry a))) := by
  let p:=regs x carry t a
  let S:=loadedStore p flagArgs out
  let first:=out++Packed.Writer.file [(0,carry)]
  let end1:=loadedStore p flagArgs first
  have parentBound (i : Fin 6) : p i≤t:=by fin_cases i <;> simp [p,regs] <;> omega
  have bound (i : Fin 8) : S.reg i≤t:=by fin_cases i <;> simp [S,p,regs,loadedStore,flagArgs,Expr.literal,Expr.shift,Expr.value];omega
  have clean : ∀r∈refs,r.1≠6 ∧ r.1≠7:=by simp [refs,gateRefs]
  have A:=requested S 6 7 refs (by decide) rfl rfl clean
  have op : effective S.reg refs=(Flat.Scatter.program [(0,carry)]).flatMap RecordSource.gate:=by
    simp [effective,S,refs,gateRefs,loadedStore,flagArgs,p,regs,Expr.literal,Expr.shift,Expr.value,
      Flat.Scatter.program,Flat.Scatter.line,Flat.binaryRow,RecordSource.gate,Packed.Writer.lut]
  rw [op] at A
  have written : Does flag S (billing S.reg refs) end1:=A
  have fee:=Compare.fee S.reg refs t bound
  rw [show refs.length=3 by rfl] at fee
  obtain ⟨u,hu,l⟩:=invocation flag flagArgs p out end1 (billing S.reg refs) t 1 written parentBound bound fit_flags
  let ps:=Packed.Writer.series x x (carry+1) (carry+1) 1 a
  let end2:=Packed.Writer.active (x+a*1) (x+a*1) (carry+1+a) (carry+1+a) 0 (first++Packed.Writer.file ps)
  have params : loadedStore p wordArgs first=Packed.Writer.active x x (carry+1) (carry+1) a first:=by
    ext j
    · fin_cases j <;> simp [p,regs,wordArgs,loadedStore,Expr.literal,Expr.shift,Expr.value,Packed.Writer.active,Nat.add_comm]
    · rfl
  obtain ⟨r,hr,R⟩:=Packed.Writer.generated x x (carry+1) (carry+1) 1 a t first (by simpa using src.trans (by omega : carry≤t))
    (by simpa using src.trans (by omega : carry≤t)) (by omega) (by omega)
  have ran : Does (Packed.Writer.loop 1) (loadedStore p wordArgs first) r end2:=by rw [params];exact R
  have limit (i : Fin 8) : end2.reg i≤t:=by fin_cases i <;> simp [end2,Packed.Writer.active] <;> omega
  obtain ⟨v,hv,rr⟩:=invocation (Packed.Writer.loop 1) wordArgs p first end2 r t 1 ran parentBound limit fit_word
  have path:=Does.seq l rr
  have output : first++Packed.Writer.file ps=out++Compare.file (seed x carry a):=by
    change (out++Packed.Writer.file [(0,carry)])++Packed.Writer.file ps=out++Packed.Writer.file ([(0,carry)]++ps)
    rw [Packed.Writer.append_file,List.append_assoc]
  change Does program (state x carry t a out) _ (state x carry t a (first++Packed.Writer.file ps)) at path
  rw [output] at path
  exact ⟨_,by unfold cost;omega,path⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SeedCode
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SeedCode.generated
