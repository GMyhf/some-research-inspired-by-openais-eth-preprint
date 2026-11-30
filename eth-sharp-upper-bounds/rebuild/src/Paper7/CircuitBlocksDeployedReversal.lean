import Paper7.CircuitBlocksDeployedRows
import Paper7.NativePublicBinaryField
/-! Convert the whole little-endian result returned by a block
evaluator to the signed MSB-first file consumed by D2. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Emit NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat

def backwards (n:Term k):=times n (put (.read ((n.up.minus (.constant 1)).minus index)))

theorem reversed_view (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (fits:n.eval v≤cap) (lim:n.eval v≤U):
    text_ U m cap (backwards n) v=(view m 0 (n.eval v)).reverse:=by
  classical
  let N:=n.eval v
  have rev:(view m 0 N).reverse=List.ofFn (fun i:Fin N=>m (N-1-i.val:ℕ)):=by
    rw [view_ofFn,NativePublicBinary.reverse_ofFn];apply congrArg List.ofFn;funext i
    have eq:0+i.rev.val=N-1-i.val:=by change 0+(N-(i.val+1))=N-1-i.val;omega
    rw [eq]
  rw [backwards,repeat_ _ _ _ _ _ _ lim,rev,←flatten_range N (fun j=>m (N-1-j:ℕ))]
  apply List.flatMap_congr;intro j hj;have small:=List.mem_range.mp hj
  rw [one_];congr 1;apply determined
  let q:=((n.up.minus (.constant 1)).minus index).eval (extend v j)
  have loc:q=N-1-j:=by change n.up.eval (extend v j)-1-index.eval (extend v j)=_;rw [Term.lifted,index_value]
  change (q<cap ∧ m (q:ℤ)=true)↔_
  have bound:q<cap:=by rw [loc];change j<N at small;change N≤cap at fits;omega
  rw [loc] at bound ⊢;exact and_iff_right bound

theorem reverse_file:Prints (fun x:Word=>x) List.reverse:=by
  let n:Term 1:=.var 0
  obtain ⟨D,o,f,A,e,clk,write⟩:=plain_plan .empty (backwards n) (succT n) n
  refine ⟨D,o,f,A,e,clk,?_⟩;intro x
  let inp:=Fields.word x;let v:=fun _:Fin 1=>x.length
  have out:=write inp (show 0 < inp.1+1 from Nat.zero_lt_succ _)
  change Fields.bits (f inp)=text_ (x.length+1) (rows 0 (memory (Fields.bits (Fields.word x))) (Family.empty.rows v)) x.length (backwards n) v at out
  rw [Fields.bits_word] at out
  change Fields.bits (f inp)=text_ (x.length+1) (memory x) x.length (backwards n) v at out
  have shape:=reversed_view n v (memory x) x.length (x.length+1) le_rfl (Nat.le_succ _)
  rw [show n.eval v=x.length from rfl,memory_view] at shape
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (out.trans shape))

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.reverse_file
