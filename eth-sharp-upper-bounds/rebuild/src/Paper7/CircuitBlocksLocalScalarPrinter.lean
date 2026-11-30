import Paper7.CircuitBlocksLocalScalarWords
import Paper7.NativePhysicalStreamBytes
import Paper7.NativePhysicalStreamFile

namespace Paper7.CircuitBlocks.Boundary.Scalar
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream PermissionBareRecordRelation PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat

def total (p ell e:Term k):=p.times (ell.times e)
def plan (p ell e:Term k):Plan k:=times (total p ell e) (put (.and (.pure_ (less index p.up)) (.read index)))

theorem read_count (L x j:ℕ) (fits:x<2^L):memory (BitStream.low L x []) j=x.testBit j:=by
  let xs:=BitStream.low L x [];have len:xs.length=L:=by simp [xs,BitStream.low_length]
  by_cases hi:j<L
  · have digits:view (memory xs) 0 L=BitStream.low L x []:=by simpa only [len] using memory_view xs
    simpa only [Nat.zero_add] using (low_at ..).mp digits ⟨j,hi⟩
  · rw [Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
    apply memory_blank;right;change (xs.length:ℤ)≤j;omega

theorem emitted (p ell e:Term k) (v:Fin k→ℕ) (L x:ℕ) (fits:x<2^L):
    let P:=p.eval v;let N:=(total p ell e).eval v
    text_ (N+1) (memory (BitStream.low L x [])) P (plan p ell e) v=word P (ell.eval v) (e.eval v) x:=by
  classical
  let P:=p.eval v;let N:=(total p ell e).eval v;let m:=memory (BitStream.low L x [])
  have eq:N=P*(ell.eval v*e.eval v):=by simp only [N,P,total,Term.times_value]
  dsimp only;rw [plan,repeat_ _ _ _ _ _ _ (Nat.le_succ _)]
  change (List.range N).flatMap _=_
  have same:(List.range N).flatMap (fun j=>text_ (N+1) m P (put (.and (.pure_ (less index p.up)) (.read index))) (extend v j))=
      (List.range N).flatMap (fun j=>[if j<P then x.testBit j else false]):=by
    apply List.flatMap_congr;intro j _
    rw [one_];apply congrArg List.singleton;apply determined
    change ( (less index p.up).holds (extend v j) ∧ index.eval (extend v j)<P ∧ m (index.eval (extend v j):ℕ)=true) ↔_
    rw [less_,index_value,Term.lifted,show m (j:ℕ)=x.testBit j from read_count L x j fits]
    change (j<P ∧ j<P ∧ x.testBit j=true) ↔ _
    by_cases lo:j<P <;>simp [lo]
  rw [same,flatten_range,eq];rfl

theorem printer:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D out f (fun N=>C*(N+1)^d) ∧
    ∀p ell e L x:ℕ,x<2^L→f (RawFamily.binarySource (by decide : 3≤252) ![p,ell,e] (BitStream.low L x []))=Fields.word (word p ell e x):=by
  let P:Term 3:=.var 0;let E:Term 3:=.var 1;let H:Term 3:=.var 2;let U:=(total P E H).plus (.constant 1)
  obtain ⟨D,o,f,C,d,run_,text_⟩:=physical (by decide : 3≤252) .empty (plan P E H) U P
  refine ⟨D,o,f,C,d,run_,?_⟩;intro p ell e L x fit
  let v:Fin 3→ℕ:=![p,ell,e];let xs:=BitStream.low L x []
  have actual:=text_ v xs (Nat.zero_lt_succ _)
  change Fields.bits (f (RawFamily.binarySource _ v xs))=NativePhysicalSlots.Stream.text_ ((total P E H).eval v+1) (memory xs) (P.eval v) (plan P E H) v at actual
  have correct:Fields.bits (f (RawFamily.binarySource _ v xs))=word p ell e x:=actual.trans (emitted P E H v L x fit)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word correct)

end Paper7.CircuitBlocks.Boundary.Scalar
#print axioms Paper7.CircuitBlocks.Boundary.Scalar.printer

