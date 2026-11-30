import Paper7.DNNFOriginalPublicComparatorRows
import Paper7.WordMultiTapeCounterCompact

/-! The full little-endian comparison compiler is independent of the word
width and source offsets. Its real halting output is the exact physical
file of the RAM rows whose result equals the original sparse comparison. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt

def generate : Stmt RecordSource.Sym 8 := .seq prep (.seq (requests 6 7 firstRefs) (.loop 5 digit))
def unitBound (t : ℕ) := 12*(10*(t+2)+5)+4
def bound (t a : ℕ) := 14*t+7+(30*t+16+((1+unitBound t)*a+1))

theorem counted (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (out : List RecordSource.Sym) :
    ∃U,U≤bound t a ∧ Does generate (cold x y t a out) U (active (x+a) (y+a) t 0 (out++file (program x y t a))) := by
  let written:=fun j=>out++file (program x y t j)
  let path:=fun j=>active (x+(a-j)) (y+(a-j)) t j (written (a-j))
  have counter (j : ℕ) : (path j).reg 5=j:=rfl
  have body (j : ℕ) (hj : j<a) : ∃v,v≤unitBound t ∧ Does digit (path (j+1)) v (path j) := by
    let h:=a-(j+1)
    let S:=active (x+h) (y+h) t (j+1) (written h)
    have stmt:=printed_digit (x+h) (y+h) t j (written h)
    have all_ (i : Fin 8) : S.reg i≤t+2:=by
      fin_cases i <;> simp [S,active,h] <;> omega
    have cap : billing S.reg fourRefs≤12*(10*(t+2)+5)+1:=fee S.reg fourRefs (t+2) all_
    have nxt : h+1=a-j:=by dsimp [h];omega
    have x' : x+h+1=x+(a-j):=by omega
    have y' : y+h+1=y+(a-j):=by omega
    have data : written h++file (cell (x+h) (y+h) t)=written (a-j):=by
      rw [←nxt];simp [written,program,add_file,List.append_assoc]
    refine ⟨billing S.reg fourRefs+3,by unfold unitBound;omega,?_⟩
    change Does digit S (billing S.reg fourRefs+3) (active (x+(a-j)) (y+(a-j)) t j (written (a-j)))
    rw [←data,←x',←y']
    exact stmt
  obtain ⟨v,hv,loop⟩:=bounded_countdown 5 digit path a (unitBound t) (fun j _=>counter j) body
  have A:=prepared x y t a out
  have B:=initial_row x y t a out
  have left : path a=active x y t a (out++file (program x y t 0)):=by simp [path,written]
  have right : path 0=active (x+a) (y+a) t 0 (out++file (program x y t a)):=by simp [path,written]
  rw [left,right] at loop
  exact ⟨_,by unfold bound;omega,Does.seq A (Does.seq B loop)⟩

def blank : RecordSource.Sym := .call (.plain .halt)
def compiler := Compact.target generate RecordSource.Printer.symbol blank
def layout := Compact.program generate
def machine := CounterCode.machine compiler layout
def initial (x y t a : ℕ) := frame compiler layout ((cold x y t a []).atPC (Compact.label generate 0))

theorem ordinary (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) :
    let out:=file (program x y t a)
    ∃U,U≤bound t a ∧
      let C:=MultiTape.run machine (initial x y t a) U
      C.head 8=out.length ∧ (∀z,C.tape 8 z=RecordSource.Printer.symbol (Streaming.sym blank out z)) ∧
        machine.table[MultiTape.code (MultiTape.read C)]=none := by
  obtain ⟨u,budget,code⟩:=counted x y t a hx hy []
  have go:=Compact.ordinary RecordSource.Printer.symbol blank code
  change MultiTape.run machine (initial x y t a) u=_ ∧ _ at go
  dsimp only
  refine ⟨u,budget,?_,?_,go.2⟩
  · exact congrArg (fun c=>c.head 8) go.1
  · intro z;exact congrArg (fun c=>c.tape 8 z) go.1

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare.ordinary
