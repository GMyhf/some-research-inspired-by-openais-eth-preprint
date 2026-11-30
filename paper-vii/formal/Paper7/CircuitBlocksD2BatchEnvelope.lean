import Paper7.CircuitBlocksD2PrimeController
import Paper7.CircuitBlocksBoundaryRawMachine

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open Emit

def envelope (B n v:ℕ) (xs:List Bool):List Bool:=Fields.unary B++(Fields.unary n++(Fields.unary v++xs))
def marks (n:Term k):Plan k:=.seq (times n (literal [true])) (literal [false])
def prefixPlan (b n v:Term k) (P:Plan k):Plan k:=.seq (marks b) (.seq (marks n) (.seq (marks v) P))
def envelopePlan:=prefixPlan ((.var 0):Term 5) ((Term.var 1).plus (.constant 1)) ((Term.var 2).plus (.var 3)) listScript

theorem marks_value (n:Term k) (z:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (limit:n.eval z≤U):
    text_ U m cap (marks n) z=Fields.unary (n.eval z):=by
  rw [marks,text_,repeat_ _ _ _ _ _ _ limit,literal_]
  simp only [literal_,Fields.unary]
  congr 1
  rw [←List.map_eq_flatMap]
  simp

theorem in_envelope (B M l r:ℕ) (xs:List Bool):
    let z:=commandArgs B M l r xs.length
    text_ (listReserve.eval z) (memory xs) xs.length envelopePlan z=envelope B (M+1) (l+r) (requests B M l r xs):=by
  let z:=commandArgs B M l r xs.length;let U:=listReserve.eval z
  let Q:=NativeD2ReplySource.count B
  have upper:B≤Q:=by dsimp [Q,NativeD2ReplySource.count,NormalBarrier.Isolation.cap];nlinarith
  have dim:U=Q+M+(l+r)+xs.length+(1+(l+r)*(Q-2))+2:=by
    dsimp only [U,listReserve,reserve,Term.plus,Term.eval,Bin.eval]
    rw [length_,cap_]
    change NormalBarrier.Isolation.cap B+1+M+(l+r)+xs.length+(1+(l+r)*((cutoff ((.var 0):Term 5)).eval z+1-2))+2=_
    rw [cap_];rfl
  have x:((.var 0):Term 5).eval z=B:=rfl
  have y:((Term.var 1:Term 5).plus (.constant 1)).eval z=M+1:=rfl
  have h:((Term.var 2:Term 5).plus (.var 3)).eval z=l+r:=rfl
  change text_ U (memory xs) xs.length (prefixPlan _ _ _ _) z=_
  rw [prefixPlan,text_,text_,text_,marks_value _ _ _ _ _ (by rw [x];omega),
    marks_value _ _ _ _ _ (by rw [y];omega),marks_value _ _ _ _ _ (by rw [h];omega),x,y,h]
  exact congrArg (fun t=>envelope B (M+1) (l+r) t) (list_ ((.var 0):Term 5) (.var 1) (.var 2) (.var 3) (.var 4) z xs rfl)

theorem envelope_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(B M l r:ℕ) (xs:List Bool),f (original B M l r xs)=Fields.word (envelope B (M+1) (l+r) (requests B M l r xs)):=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=NativePhysicalSlots.Stream.physical (by decide:5≤252) .empty envelopePlan listReserve (.var 4)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro B M l r xs
  let z:=commandArgs B M l r xs.length
  have bits:=write z xs (show 0<listReserve.eval z by change 0<_+2;omega)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (bits.trans (in_envelope B M l r xs)))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.envelope_file

