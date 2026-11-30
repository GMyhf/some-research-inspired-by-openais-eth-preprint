import Paper7.DNNFOriginalPublicBagGeometry
import Paper7.DNNFOriginalPublicBagBounds
import Paper7.WordMultiTapeCounterRowExecution

/-! One fixed ordinary machine physically derives the bank layout,
generates the complete Boolean program for a bag, rewinds the generated
stream and executes it on the unchanged original data tape. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def generate : Stmt RecordSource.Sym 33:=.seq (Stmt.Placement.rename (parentBank 9 23) Geometry.prepare) BagControl.program
def inputRegs (x L a w q : ℕ):=(BagControl.record x L 0 0 a w q []).reg
def machine:=CounterRows.machine generate
def initial_ (x L a w q : ℕ) (m : ℤ→Bool):=CounterRows.boot generate (inputRegs x L a w q) m
def arena (L a w : ℕ):=location L a (w+1)
def rowNumber (a w q : ℕ):=q*(1+2*a+w*(21*a+15))
def runtime (L a w q : ℕ):=arena L a w+Geometry.prepTime L a w q+BagControl.cost (arena L a w) a w q+
  8*(rowNumber a w q*(6*ceiling (arena L a w) a+3))+15

theorem executed (m : ℤ→Bool) (x L a w q : ℕ) (fields : location x a q≤L) :
    let C:=location L a w
    let T:=arena L a w
    let rs:=sortRows L C T a w q x
    ∃u,u≤runtime L a w q ∧ let R:=MultiTape.run machine (initial_ x L a w q m) u
       (∀z,R.tape 36 z 0=Interpreter.rows 0 m rs z) ∧ machine.table.get (MultiTape.code (MultiTape.read R))=none := by
  let C:=location L a w
  let T:=arena L a w
  let rs:=sortRows L C T a w q x
  have room : C+a+1≤T:=by simp [C,T,arena,location,Nat.succ_mul,Nat.add_assoc]
  have bounds : L≤C:=Nat.le_add_right _ _
  have mult (i : ℕ) : i ≤ i*(a+1):=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (show 1≤a+1 from by omega)
  have qfit : q≤L:=by have :=mult q;unfold location at fields;omega
  have wfit : w≤C:=by have:=mult w;dsimp [C,location];omega
  have xfit : x≤L:=(Nat.le_add_right _ _).trans fields
  have inputsFit : ∀i,inputRegs x L a w q i≤T:=pack_limit _ _ 23 T (fun i=>by fin_cases i <;> simp [BagControl.regs] <;> omega)
  obtain ⟨v,hv,generated⟩:=BagControl.generated x L C T a w q [] fields le_rfl room
  have adjusted:=parent_run 23 (Geometry.computed x L a w q [])
  have produced : Does generate ⟨inputRegs x L a w q,[]⟩ (Geometry.prepTime L a w q+v) (BagControl.record x L C T a w 0 (Compare.file rs)):=Does.seq adjusted generated
  obtain ⟨u,hu,mem,stopped⟩:=CounterRows.physical generate (inputRegs x L a w q) T inputsFit m rs _ _ produced rfl
  have bill:=Flat.line_fee rs (ceiling T a) (inside x L C T a w q fields le_rfl room)
  have nrows : rs.length=rowNumber a w q:=count x L C T a w q
  rw [nrows] at bill
  exact ⟨u,by change u≤T+Geometry.prepTime L a w q+BagControl.cost T a w q+8*(rowNumber a w q*(6*ceiling T a+3))+15;omega,mem,stopped⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Hardware.executed
