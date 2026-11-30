import Paper7.CircuitBlocksCountDeviceCall
import Paper7.CircuitBlocksLocalPhysicalPorts

namespace Paper7.CircuitBlocks.Boundary.Scalar
open NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat

def outer (i:Fin k):Term (k+1):=(Term.var i).up
def flagPlan (p ell e:Term k) (c:Rel k):Plan k:=
  times (total p ell e) (put (.and (.pure_ (.eq index (.constant 0))) (c.pull outer)))

theorem flag_word (p ell e:Term k) (c:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (b:Bool)
    (observed:c.holds v m cap↔b=true):
    text_ ((total p ell e).eval v+1) m cap (flagPlan p ell e c) v=word (p.eval v) (ell.eval v) (e.eval v) b.toNat:=by
  classical
  let P:=p.eval v;let N:=(total p ell e).eval v
  have size:N=P*(ell.eval v*e.eval v):=by simp only [N,P,total,Term.times_value]
  rw [flagPlan,repeat_ _ _ _ _ _ _ (Nat.le_succ _)]
  change (List.range N).flatMap _=_
  have same:(List.range N).flatMap (fun j=>text_ (N+1) m cap (put (.and (.pure_ (.eq index (.constant 0))) (c.pull outer))) (extend v j))=
      (List.range N).flatMap (fun j=>[if j<P then b.toNat.testBit j else false]):=by
    apply List.flatMap_congr;intro j hj
    have low:=List.mem_range.mp hj
    have room:0<P:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul] at size;omega
    have env:Family.Window.args outer (extend v j)=v:=by
      funext i;exact Term.lifted (.var i) v j
    rw [one_];apply congrArg List.singleton;apply determined
    change (index.eval (extend v j)=0 ∧ (c.pull outer).holds (extend v j) m cap)↔_
    rw [index_value,Rel.pulled,env,observed]
    by_cases jp:j<P <;>cases b <;>simp [jp,Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  rw [same,flatten_range,size];rfl

def positiveTest (n:Term k):Rel k:=.ex n (.read index)

theorem detects_positive (n:Term k) (v:Fin k→ℕ) (L x:ℕ) (size:n.eval v=L) (fit:x<2^L):
    (positiveTest n).holds v (memory (BitStream.low L x [])) L↔0<x:=by
  change (∃i<n.eval v,index.eval (extend v i)<L ∧ memory (BitStream.low L x []) (index.eval (extend v i):ℕ)=true)↔_
  simp only [size,index_value,read_count L x _ fit]
  constructor
  · rintro ⟨i,_,_,h⟩;by_contra! z;rw [Nat.eq_zero_of_le_zero z] at h;simp at h
  · intro h
    have existsBit:∃i,x.testBit i=true:=by
      by_contra! bad
      have eq:x=0:=Nat.eq_of_testBit_eq (fun i=>by simp [bad i])
      omega
    obtain ⟨i,bit⟩:=existsBit
    have bound:i<L:=by by_contra! ge;rw [Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) ge))] at bit;contradiction
    exact ⟨i,bound,bound,bit⟩

def flagged (same:Bool):Plan 4:=flagPlan (.var 0) (.var 1) (.var 2)
  (if same then BlockEntry.equalTest (.var 3) else positiveTest (.var 3))
def flagLimit:Term 4:=(total (.var 0) (.var 1) (.var 2)).plus (.constant 1)
def flagFamily (same:Bool):Family 4:=writer (flagged same) flagLimit (.var 3)
def flagOutput (same:Bool):CircuitLanguages.Preparation.FamilyFile.Selection 4:=select (width flagLimit (flagged same)) (.var 3)

theorem equality_value (p ell e:ℕ) (xs:List Bool):
    CircuitLanguages.Preparation.FamilyFile.result (flagFamily true) (flagOutput true) ![p,ell,e,xs.length] (memory xs)=word p ell e (BlockEntry.equality xs).toNat:=
  (measured_text (flagged true) flagLimit (.var 3) _ _ (Nat.zero_lt_succ _)).trans
    (flag_word (.var 0) (.var 1) (.var 2) (BlockEntry.equalTest (.var 3)) ![p,ell,e,xs.length] _ xs.length _
      (BlockEntry.detects _ _ xs rfl _ le_rfl))

theorem support_value (p ell e L x:ℕ) (fits:x<2^L):
    CircuitLanguages.Preparation.FamilyFile.result (flagFamily false) (flagOutput false) ![p,ell,e,L] (memory (BitStream.low L x []))=
      word p ell e (decide (0<x)).toNat:=
  (measured_text (flagged false) flagLimit (.var 3) _ _ (Nat.zero_lt_succ _)).trans
    (flag_word (.var 0) (.var 1) (.var 2) (positiveTest (.var 3)) ![p,ell,e,L] _ L _
      ((detects_positive _ _ L x rfl fits).trans decide_eq_true_iff.symm))

end Paper7.CircuitBlocks.Boundary.Scalar
#print axioms Paper7.CircuitBlocks.Boundary.Scalar.equality_value
#print axioms Paper7.CircuitBlocks.Boundary.Scalar.support_value

