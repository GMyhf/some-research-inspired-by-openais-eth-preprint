import Paper7.NativeDfsLeafProductLoop
import Paper7.RegionSquareArithmetic
import Paper7.RegionDeploymentKeys
import Paper7.RegionDeploymentMeasured
/-! A uniform ordinary fold. Each iteration passes the actual ordinal and
caller file to its subroutine and resumes with the complete returned number.
The on-tape flag ends the fold after its last argument. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square.Fold
open NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Square.Arithmetic

def unit (p:Bool):ℕ:=p.toNat
structure Source where
  n:ℕ
  w:ℕ
  origin:Word
  value:ℕ→ℕ

def Source.file (x:Source):Word:=pair (tally x.n) (pair (tally x.w) x.origin)
def Source.request (x:Source) (j:ℕ):Word:=pair x.origin (tally j)
def Source.reply (x:Source) (j:ℕ):Word:=bits x.w (x.value j)
def Source.acc (x:Source) (p:Bool):ℕ→ℕ
  | 0=>unit p
  | j+1=>op p (x.acc p j) (x.value j)
def Source.step (x:Source) (p:Bool) (j:ℕ):Word:=pair x.file (pair (tally j) (bits x.w (x.acc p j)))
def Source.state (x:Source) (p:Bool) (j:ℕ):Word:=if j<x.n then x.step p j else bits x.w (x.acc p x.n)

structure Visit where
  x:Source
  j:ℕ
  live:j<x.n

def Visit.input (p:Bool) (z:Visit):Word:=false::z.x.step p z.j
def Visit.answer (z:Visit):Word:=z.x.reply z.j
def Visit.received (p:Bool) (z:Visit):Word:=pair z.answer (z.input p)
def Visit.result (p:Bool) (z:Visit):Word:=decide (z.j+1=z.x.n)::z.x.state p (z.j+1)

theorem previous (p:Bool):Prints (Visit.input p) (fun z=>z.x.step p z.j):=dropOne (fun _:Visit=>false) _
theorem requested (p:Bool):Prints (Visit.input p) (fun z=>z.x.request z.j):=
    (previous p).first.second.second.both (previous p).second.first

theorem result_file (p:Bool):Prints (Visit.received p) (Visit.result p):=by
  let src:=Visit.received p
  let after_:Prints src (fun z=>z.x.step p z.j):=(copy src).second.then_ (previous p)
  have pos:Prints src (fun z=>tally z.j):=after_.second.first
  have val_:Prints src (fun z=>bits z.x.w (z.x.acc p (z.j+1))):=
    calculated src (fun z=>z.x.w) (fun z=>z.x.acc p z.j) (fun z=>z.x.value z.j) p after_.second.second (copy src).first
  have nxt:=after_.first.both (pos.successor.both val_)
  let ns:=fun z:Visit=>![z.x.n,z.j+1]
  have fields (i:Fin 2):Prints src (fun z=>tally (ns z i)):=by
    fin_cases i
    · exact after_.first.first
    · exact pos.successor
  have rem:=term src (by decide:2≤252) ns fields ((Term.var 0).minus (.var 1))
  apply (rem.ifEmpty (val_.tag true) (nxt.tag false)).congr;intro z
  change (if (tally (z.x.n-(z.j+1))).length=0 then _ else _)=_
  rw [show (tally (z.x.n-(z.j+1))).length=z.x.n-(z.j+1) from List.length_replicate]
  by_cases last:z.j+1=z.x.n
  · rw [if_pos (by omega)]
    change true::bits z.x.w (z.x.acc p (z.j+1))=decide (z.j+1=z.x.n)::z.x.state p (z.j+1)
    rw [last,decide_eq_true rfl,Source.state,if_neg (Nat.lt_irrefl _)]
  · have more:z.j+1<z.x.n:=by have:=z.live;omega
    rw [if_neg (by omega)]
    change false::z.x.step p (z.j+1)=decide (z.j+1=z.x.n)::z.x.state p (z.j+1)
    rw [decide_eq_false last,Source.state,if_pos more]

def Wide:={x:Source//0<x.w}
theorem start_file (p:Bool):Prints (Source.file∘(Subtype.val:Wide→Source)) (fun x=>x.val.step p 0):=by
  let src:=Source.file∘(Subtype.val:Wide→Source)
  let rd:=copy src
  have W:Prints src (fun x=>tally x.val.w):=rd.second.first
  have N:Prints src (fun x=>tally (x.val.w-1)):=by
    apply term src (by decide:1≤252) (fun z=>![z.val.w]) _ ((Term.var 0).minus (.constant 1))
    intro j;fin_cases j;exact W
  have first_:Prints src (fun x=>bits x.val.w (unit p)):=by
    cases p
    · exact (Deployment.zero_word W).congr (fun x=>(low_zero x.val.w).symm)
    · apply ((Deployment.zero_word N).tag true).congr;intro x
      have pos:=x.property
      obtain ⟨w,hw⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      change true::List.replicate (x.val.w-1) false=BitStream.low x.val.w 1 []
      rw [hw,BitStream.low]
      simp [low_zero]
  exact rd.both ((constant src []).both first_)

theorem bounds (x:Source) (p:Bool) (j:ℕ) (ok:j<x.n):(x.step p j).length≤6*(x.file.length+1):=by
  have large:x.file.length=2*x.n+(2*x.w+x.origin.length+1)+1:=by
    simp only [Source.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  simp only [Source.step,NativeDfsLeaf.Product.pair_size,Arithmetic.length_bits,tally,List.length_replicate];omega

end Paper7.RegionHierarchy.Square.Fold
#print axioms Paper7.RegionHierarchy.Square.Fold.result_file
#print axioms Paper7.RegionHierarchy.Square.Fold.start_file
