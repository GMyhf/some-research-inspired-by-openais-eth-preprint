import Paper7.CircuitBlocksD2RootCoordinates
import Paper7.CircuitBlocksLocalScalarFamily
import Paper7.NativePublicBinaryField

namespace Paper7.CircuitBlocks.Boundary.Monomial
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation PermissionBarePhysicalField

def replyBit (p ell e r t:Term k):Rel k:=
  let a:=(p.times (r.times e)).plus ((p.minus (.constant 1)).minus t)
  .and (.pure_ (less r ell)) (.read a)
def replyPlan (p ell e L:Term k):Plan k:=
  times L (times p.up (put (replyBit p.up.up ell.up.up e.up.up index.up index)))
def padded (ell:ℕ) (c:ℕ→ℕ) (j:ℕ):ℕ:=if j<ell then c j else 0

theorem one_reply (p ell e r t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (rank:0<e.eval v) (bit:t.eval v<p.eval v) (law:firstWords m (p.eval v) (ell.eval v) (e.eval v) c):
    (replyBit p ell e r t).holds v m ((ell.eval v*e.eval v)*p.eval v)↔
      (padded (ell.eval v) c (r.eval v)).testBit (p.eval v-1-t.eval v)=true:=by
  let P:=p.eval v;let E:=e.eval v;let length_:=ell.eval v;let R:=r.eval v;let i:=P-1-t.eval v
  have small:i<P:=by dsimp [i,P];omega
  simp only [replyBit,Rel.holds,less_,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]
  change (R<length_ ∧ P*(R*E)+i<length_*E*P ∧ m (P*(R*E)+i:ℕ)=true)↔(padded length_ c R).testBit i=true
  by_cases hit:R<length_
  · have nr:R*E<length_*E:=Nat.mul_lt_mul_of_pos_right hit rank
    have edge:P*(R*E)+P≤length_*E*P:=by
      rw [Nat.mul_comm (length_*E),←Nat.mul_succ];exact Nat.mul_le_mul_left P nr
    have digit:=((low_at ..).mp (law R hit)) ⟨i,small⟩
    rw [padded,if_pos hit];change _↔(c R).testBit i=true
    change m (P*(R*E)+i:ℕ)=(c R).testBit i at digit
    rw [digit];exact and_iff_right hit |>.trans (and_iff_right (by omega))
  · simp [padded,hit]

theorem reply_stream (p ell e L:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (rank:0<e.eval v) (law:firstWords m (p.eval v) (ell.eval v) (e.eval v) c):
    let U:=p.eval v+L.eval v+1
    text_ U m (ell.eval v*e.eval v*p.eval v) (replyPlan p ell e L) v=
      NativeMoment.indexFile (p.eval v) (L.eval v) (padded (ell.eval v) c):=by
  classical
  let P:=p.eval v;let Z:=ell.eval v;let E:=e.eval v;let K:=L.eval v;let U:=P+K+1;let cap:=Z*E*P
  dsimp only
  rw [replyPlan,repeat_ _ _ _ _ _ _ (by omega),NativeMoment.indexFile,NativeMoment.blocks]
  apply List.flatMap_congr;intro r _
  have loop:=repeat_ p.up (put (replyBit p.up.up ell.up.up e.up.up index.up index)) U m cap (extend v r) (by rw [Term.lifted];dsimp only [U,P];omega)
  rw [loop,Term.lifted,low_digits,NativePublicBinary.reverse_ofFn]
  have reversed:List.ofFn (fun i:Fin P=>(padded Z c r).testBit i.rev.val)=List.ofFn (fun i:Fin P=>(padded Z c r).testBit (P-1-i.val)):=by
    apply congrArg List.ofFn;funext i;rw [Fin.val_rev];congr 1;omega
  rw [reversed]
  change (List.range P).flatMap _=List.ofFn _
  rw [←flatten_range P (fun j=>(padded Z c r).testBit (P-1-j))]
  apply List.flatMap_congr;intro j hj
  rw [one_];apply congrArg List.singleton;apply determined
  have actual:=one_reply p.up.up ell.up.up e.up.up index.up index (extend (extend v r) j) m c
    (by simpa only [Term.lifted] using rank) (by simpa only [Term.lifted,index_value] using List.mem_range.mp hj)
    (by simpa only [Term.lifted] using law)
  simpa only [Term.lifted,index_value] using actual

def replyArgs (p ell e L:ℕ):Fin 4→ℕ:=![p,ell,e,L]
def replyTick:Term 4:=((Term.var 0).plus (.var 3)).plus (.constant 1)
def replyCap:Term 4:=((Term.var 1).times (.var 2)).times (.var 0)
def replyScript:=replyPlan ((.var 0):Term 4) (.var 1) (.var 2) (.var 3)

set_option maxHeartbeats 1400000 in
theorem row_file:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin D a f (fun n=>K*(n+1)^d) ∧
    ∀(p ell e L:ℕ) (xs:List Bool) (c:ℕ→ℕ),0<e→firstWords (memory xs) p ell e c→
      f (RawFamily.binarySource (by decide:4≤252) (replyArgs p ell e L) xs)=
        Fields.word (NativeMoment.indexFile p L (padded ell c)):=by
  obtain ⟨D,a,f,K,d,run_,printed⟩:=physical (by decide:4≤252) .empty replyScript replyTick replyCap
  refine ⟨D,a,f,K,d,run_,?_⟩;intro p ell e L xs c rank data
  let v:=replyArgs p ell e L
  have positive:0<replyTick.eval v:=Nat.zero_lt_succ _
  have out:=printed v xs positive
  have capEval:replyCap.eval v=ell*e*p:=by rw [replyCap,Term.times_value,Term.times_value];rfl
  have tick:replyTick.eval v=p+L+1:=rfl
  rw [tick,capEval] at out
  change Fields.bits (f (RawFamily.binarySource _ v xs))=text_ (p+L+1) (memory xs) (ell*e*p) replyScript v at out
  have value:=reply_stream ((.var 0):Term 4) (.var 1) (.var 2) (.var 3) v (memory xs) c rank data
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (out.trans value))

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.row_file

