import Paper7.CircuitBlocksD2MonomialPrinter
import Paper7.CircuitBlocksD2ReplyRow
import Paper7.NativeGraphRawFrame
import Paper7.CircuitLanguageScratchMap

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def cutoff (b:Term k):Term k:=(Term.constant 16).times ((b.plus (.constant 2)).times (b.plus (.constant 2)))
def rootLength (l r q:Term k):Term k:=(Term.constant 1).plus ((l.plus r).times (q.minus (.constant 2)))
def dims (M l r q:Term k):Fin 6→Term k:=![M,l,r,q,M.plus (.constant 1),rootLength l r q]
def numbers (M l r q:ℕ):Fin 6→ℕ:=![M,l,r,q,M+1,1+(l+r)*(q-2)]
def source (M l r q:ℕ) (input_:List Bool):Input:=RawFamily.binarySource (by decide:6≤252) (numbers M l r q) input_
def requestPlan (M l r q srcLen:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:6≤252) (fun i=>NativeGraphFrame.unary (by decide:6≤252) i (dims M l r q i))
    (interval (.constant 0) srcLen)
def recordPlan (F:Plan k):Plan k:=.seq (expand (fun b=>[true,b]) F) (literal [false])
def listPlan (B M l r n:Term k):Plan k:=
  times ((cutoff B).plus (.constant 1)) (.guard_ (.pure_ (NativePrimeTrialFormula.oddTest index))
    (recordPlan (requestPlan M.up l.up r.up index n.up)))
def primes (B:ℕ):List ℕ:=(List.range (NativeD2ReplySource.count B)).filter (fun q=>decide (q.Prime ∧ q≠2))
def requests (B M l r:ℕ) (xs:List Bool):List Bool:=Scratch.Map.media (fun q=>Fields.bits (source M l r q xs)) (primes B)
def reserve (B M l r n:Term k):Term k:=
  let Q:=(cutoff B).plus (.constant 1)
  ((((Q.plus M).plus (l.plus r)).plus n).plus (rootLength l r Q)).plus (.constant 2)

theorem cap_ (B:Term k) (v:Fin k→ℕ):(cutoff B).eval v=NormalBarrier.Isolation.cap (B.eval v):=by
  simp [cutoff,Term.times_value,Term.plus,Term.eval,Bin.eval,NormalBarrier.Isolation.cap,pow_two]
theorem length_ (l r q:Term k) (v:Fin k→ℕ):(rootLength l r q).eval v=1+(l.eval v+r.eval v)*(q.eval v-2):=by
  simp [rootLength,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]
theorem numbers_ (M l r q:Term k) (v:Fin k→ℕ):(fun i=>(dims M l r q i).eval v)=numbers (M.eval v) (l.eval v) (r.eval v) (q.eval v):=by
  funext i;fin_cases i <;>first | rfl | exact length_ .. 

theorem framed (M l r q n:Term k) (v:Fin k→ℕ) (xs:List Bool) (U:ℕ) (len:n.eval v=xs.length) (size:xs.length≤U)
    (params:∀i,numbers (M.eval v) (l.eval v) (r.eval v) (q.eval v) i≤U):
    text_ U (memory xs) xs.length (requestPlan M l r q n) v=Fields.bits (source (M.eval v) (l.eval v) (r.eval v) (q.eval v) xs):=by
  have fits:∀i,(dims M l r q i).eval v≤U:=fun i=>(congrFun (numbers_ M l r q v) i) ▸ params i
  rw [requestPlan,NativeGraphFrame.framed _ _ _ _ _ _ _ fits,numbers_,interval_ _ _ _ _ _ _ (len ▸ size) (by change 0+n.eval v≤xs.length;omega),len,show (Term.constant 0:Term k).eval v=0 from rfl,memory_view] 
  rfl

theorem include_records (l:List ℕ) (test:ℕ→Bool) (f:ℕ→List Bool):
    l.flatMap (fun q=>if test q then f q else [])=(l.filter test).flatMap f:=by
  induction l with
  | nil=>rfl
  | cons q rest ih=>cases h:test q <;>simp [h,ih]

theorem list_ (B M l r n:Term k) (v:Fin k→ℕ) (xs:List Bool) (len:n.eval v=xs.length):
    text_ ((reserve B M l r n).eval v) (memory xs) xs.length (listPlan B M l r n) v=
      requests (B.eval v) (M.eval v) (l.eval v) (r.eval v) xs:=by
  classical
  let Q:=NativeD2ReplySource.count (B.eval v);let U:=(reserve B M l r n).eval v
  let V:=l.eval v+r.eval v;let M0:=M.eval v;let L:=l.eval v;let R:=r.eval v
  have qval:((cutoff B).plus (.constant 1)).eval v=Q:=by change (cutoff B).eval v+1=Q;rw [cap_];rfl
  have max_:U=Q+M0+V+xs.length+(1+V*(Q-2))+2:=by
    simp only [U,reserve,Term.plus,Term.eval,Bin.eval,length_,cap_,len,Q,NativeD2ReplySource.count];rfl
  rw [listPlan,repeat_ _ _ _ _ _ _ (by rw [qval];change Q≤U;omega),qval]
  let ok:=fun q:ℕ=>decide (q.Prime ∧ q≠2);let word:=fun q=>Scratch.Map.record (Fields.bits (source M0 L R q xs))
  change (List.range Q).flatMap _=_
  trans (List.range Q).flatMap (fun q=>if ok q then word q else [])
  · apply List.flatMap_congr;intro q hq
    have small:q<Q:=List.mem_range.mp hq
    let z:=extend v q
    change (if (NativePrimeTrialFormula.oddTest index).holds z then text_ U (memory xs) xs.length (recordPlan _) z else [])=_
    rw [NativePrimeTrialFormula.odd_,index_value]
    by_cases good:q.Prime ∧ q≠2
    · rw [if_pos good,if_pos (show ok q=true from decide_eq_true good),recordPlan,text_,expanded,literal_]
      have big:V*(q-2)≤V*(Q-2):=Nat.mul_le_mul_left _ (by omega)
      have pars:∀i,numbers M0 L R q i≤U:=by
        intro i;fin_cases i <;>dsimp [numbers] <;>dsimp [V,L,R,M0] at * <;>omega
      have eq:=framed M.up l.up r.up index n.up z xs U (by rw [Term.lifted,len]) (by omega)
        (by simpa only [z,Term.lifted,index_value] using pars)
      rw [eq];simp only [z,Term.lifted,index_value];rfl
    · rw [if_neg good,if_neg (fun h=>good (of_decide_eq_true h))]
  · rw [include_records];simp only [requests,primes,Scratch.Map.media,Scratch.Map.records,List.flatMap_map]
    rfl

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.list_

