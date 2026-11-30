import Paper7.DNNFOriginalPublicCellStages
import Paper7.DNNFOriginalPublicCellBounds
import Paper7.DNNFOriginalPublicComparisonHardware

/-! One fixed ordinary machine implements all ports of the sparse cell
from the original memory and six finite unary parameter words. No
comparison, flag, payload bit or row operand is supplied as advice. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def generate : Stmt RecordSource.Sym 15:=
  .seq (invoke Compare.generate (compareArgs false)) (.seq (invoke Compare.generate (compareArgs true))
    (.seq (invoke flagKernel flagArgs) (invoke Writer.generate payloadArgs)))

def emitTime (t a : ℕ):=4*overhead_ t a+Compare.bound t a+Compare.bound (t+3) a+flagCost t a+Writer.cost (startDigits t) a

theorem emitted (x y c d t a : ℕ) (out : List RecordSource.Sym)
    (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃u,u≤emitTime t a ∧ Does generate (bank x y c d t a out) u (bank x y c d t a (out++Compare.file (body x y c d t a))) := by
  let p1:=Compare.program x y t a
  let p2:=Compare.program y x (t+3) a
  let fr:=Flat.Relative.instantiated flags (keys c d t) (flagBase t)
  let pr:=payloadRows x y (flagAt t 0) (flagAt t 1) (startDigits t) a
  let a1:=out++Compare.file p1
  let a2:=a1++Compare.file p2
  let a3:=a2++Compare.file fr
  obtain ⟨u,hu,A⟩:=compare_call false x y c d t a out hx hy hc hd
  obtain ⟨v,hv,B⟩:=compare_call true x y c d t a a1 hx hy hc hd
  obtain ⟨z,hz,C⟩:=flag_call x y c d t a a2 hx hy hc hd
  obtain ⟨w,hw,D⟩:=payload_call x y c d t a a3 hx hy hc hd
  have end_ : a3++Compare.file pr=out++Compare.file (body x y c d t a):=by
    simp [a3,a2,a1,body,header,comparisons,p1,p2,fr,pr,Compare.add_file,List.append_assoc]
  have steps:=Does.seq A (Does.seq B (Does.seq C D))
  change Does generate (bank x y c d t a out) _ (bank x y c d t a (a3++Compare.file pr)) at steps
  rw [end_] at steps
  change u≤overhead_ t a+Compare.bound t a at hu
  change v≤overhead_ t a+Compare.bound (t+3) a at hv
  exact ⟨_,by unfold emitTime;omega,steps⟩

def emitter:=UnaryLoader.fromUnary generate RecordSource.Printer.symbol RecordSource.StreamCode.empty
def boot (x y c d t a : ℕ):=UnaryLoader.input (b := 6) generate (bank x y c d t a []).reg
def machine:=RecordSource.Physical.Producer.hardware emitter
def initial_ (x y c d t a : ℕ) (m : ℤ→Bool):=RecordSource.Physical.Producer.bootConfig (boot x y c d t a) m

def runtime (t a : ℕ):=maxAddress t a+emitTime t a+
  8*((2*(4*a+1)+(flags.gates+3)+a*stride)*(6*maxAddress t a+3))+15

theorem all_bits (m : ℤ→Bool) (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃v,v≤runtime t a ∧
      let R:=MultiTape.run machine (initial_ x y c d t a m) v
      (∀q : PairPort a,R.tape 18 (result t q) 0=(splitBlock a).run (inputs m x y c d) q) ∧
        machine.table[MultiTape.code (MultiTape.read R)]=none := by
  let ns:=(bank x y c d t a []).reg
  let p:=parameters x y c d t a
  have bounded:=parent_cap x y c d t a hx hy hc hd
  have cap (j : Fin 15) : ns j≤maxAddress t a:=by
    change ((localBank 6 8).lookup j).elim (backing p 8 j) (fun _=>0)≤_
    cases h:(localBank 6 8).lookup j
    · simp only [Option.elim_none,backing];split <;> first | apply bounded | exact Nat.zero_le _
    · exact Nat.zero_le _
  obtain ⟨w,hw,ready⟩:=emitted x y c d t a [] hx hy hc hd
  obtain ⟨u,hu,_,head,data,stop⟩:=UnaryLoader.ordinary RecordSource.Printer.symbol RecordSource.StreamCode.empty
    RecordSource.StreamCode.physical_blank ns (maxAddress t a) cap ready
  let rs:=body x y c d t a
  obtain ⟨v,hv,read_,halt⟩:=RecordSource.Physical.Producer.boolean_rows emitter (boot x y c d t a) rs m u head data stop
  have bill:=Flat.line_fee rs (maxAddress t a) (row_range x y c d t a hx hy hc hd)
  change (MultiTape.Interpreter.lines rs).length≤(body x y c d t a).length*(6*maxAddress t a+3) at bill
  rw [row_count] at bill
  have truth:=all_ports m x y c d t a hx hy hc hd
  refine ⟨v,by unfold runtime;omega,fun q=>(read_ (result t q)).trans (congrFun truth q),halt⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware.all_bits
