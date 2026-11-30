import Paper7.DNNFOriginalPublicBagRegisters

/-! Invoke the complete dynamic bag sorter from counters maintained by
the parser. Its five runtime arguments are physically copied and all
local counter heads return to zero after the call. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call
open BagScan

def arguments : Fin 9→Expr 9:=![.shift 5 0,.shift 1 0,.literal 0,.literal 0,.shift 2 0,.shift 3 0,.shift 4 0,.literal 0,.literal 0]
def layout:=padded arguments 23
def invokeBag : Stmt RecordSource.Sym 43:=invoke Hardware.generate layout

theorem argument_values (pos base a w q x active : ℕ) :
    (fun i=>(arguments i).value (vars pos base a w q x active))=BagControl.regs x base 0 0 a w q:=by
  funext i;fin_cases i <;> simp [arguments,vars,BagControl.regs,Expr.shift,Expr.literal,Expr.value]

theorem operand_shape : ∀i,(layout i).offset≤1 ∧ (layout i).terms.length≤1:=by
  apply Call.padded_size
  intro i;fin_cases i <;> decide

theorem invocation (pos base a w q x B : ℕ) (out : List RecordSource.Sym) (fields : location x a q≤base)
    (hp : pos≤B) (ha : a≤B) (hw : w≤B) (hq : q≤B) (room : next base a w≤B) :
    ∃u,u≤overhead 33 B 1+Hardware.emission base a w q ∧
      Does invokeBag (bank pos base a w q x 1 out) u
         (bank pos base a w q x 1 (out++Compare.file (localRows base a w ⟨x,q⟩))) := by
  let p:=vars pos base a w q x 1
  let C:=location base a w
  let T:=Hardware.arena base a w
  let last_:=out++Compare.file (localRows base a w ⟨x,q⟩)
  let dest:=BagControl.record x base C T a w 0 last_
  have tfit : T≤B:=by
    have h:=ceiling_next base a w
    change ceiling T a=next base a w at h
    have h':T≤ceiling T a:=by unfold ceiling;rw [Cell.Hardware.work_address];omega
    exact h'.trans (h.le.trans room)
  have cfit : C+a+1≤T:=BagSource.room .. 
  have bfit : base≤C:=Nat.le_add_right _ _
  have xfit : x≤base:=(Nat.le_add_right _ _).trans fields
  obtain ⟨v,hv,ready⟩:=Hardware.records x base a w q out fields
  have matched : Does Hardware.generate (loadedStore p layout out) v dest:=by
    rw [layout,padded_start,argument_values];exact ready
  have parentFit (i : Fin 9) : p i≤B:=by fin_cases i <;> simp [p,vars] <;> omega
  have calleeFit : ∀i,dest.reg i≤B:=pack_limit _ _ 23 B (fun i=>by fin_cases i <;> simp [BagControl.regs] <;> omega)
  obtain ⟨u,hu,ran⟩:=Call.invocation Hardware.generate layout p out dest v B 1 matched parentFit calleeFit operand_shape
  exact ⟨u,hu.trans (Nat.add_le_add_left hv _),ran⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.invocation
