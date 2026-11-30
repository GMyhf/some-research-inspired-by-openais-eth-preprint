import Paper7.DNNFExplicitNativeMarkerParity
import Paper7.PermissionBarePublicFormula

/-! The marker parity is computed by an ordinary fixed bounded
arithmetic program. The searched word has at most twice the public
slot range; every one of its carry transitions is checked. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace PermissionBarePublicFormula
open PermissionExposedPackingFormula

def everyMask (T:Term d) (p:Test (d+1)):Test d:=
  .neg (.some_ T (.both (dyadicTest index) (.neg p)))

theorem every (T:Term d) (p:Test (d+1)) (v:Fin d→ℕ) (width_:T.eval v=2^a):
    (everyMask T p).holds v ↔ ∀j<a,p.holds (extend v (2^j)):=by
  change (¬∃z<T.eval v,(dyadicTest index).holds (extend v z) ∧ ¬p.holds (extend v z))↔_
  constructor
  · intro accepted j hj;by_contra fail
    apply accepted;refine ⟨2^j,(Nat.pow_lt_pow_right (by decide:1<2) hj).trans_eq width_.symm,?_,fail⟩
    rw [tested_width,index_value];simpa only [slots_pow] using dyadic_slots j
  · intro accepted bad;rcases bad with ⟨z,hz,dy,fail⟩
    rw [tested_width,index_value,power_iff] at dy
    obtain ⟨j,rfl⟩:=dy;rw [slots_pow,width_] at hz;rw [slots_pow] at fail
    apply fail (accepted j _);by_contra! h
    exact hz.not_ge (Nat.pow_le_pow_right (by decide:0<2) h)

def transition (mask w b x:Term d):Test d:=
  iff_ (maskTest (mask.times (.constant 2)) w)
    (xor_ (maskTest mask w) (.both (maskTest mask b) (maskTest mask x)))

theorem transition_ok (mask w b x:Term d) (v:Fin d→ℕ) (scale:mask.eval v=2^j):
    (transition mask w b x).holds v ↔
       (w.eval v).testBit (j+1)=Bool.xor ((w.eval v).testBit j) ((b.eval v).testBit j && (x.eval v).testBit j):=by
  have small:mask.eval v=slots j:=by rwa [slots_pow]
  have next_:(mask.times (.constant 2)).eval v=slots (j+1):=by rw [Term.times_value,slots_pow,pow_succ,scale];rfl
  rw [transition,iff_ok,mask_correct _ _ _ next_,xor_ok,mask_correct _ _ _ small]
  change ((_ ↔ ¬(_ ↔ (maskTest mask b).holds v ∧ (maskTest mask x).holds v))↔_)
  rw [mask_correct _ _ _ small,mask_correct _ _ _ small]
  generalize (w.eval v).testBit (j+1)=s;generalize (w.eval v).testBit j=t
  generalize (b.eval v).testBit j=f;generalize (x.eval v).testBit j=g
  cases s <;>cases t <;>cases f <;>cases g <;>decide

def checked (T w b x:Term d):Test d:=
  .both (.neg (maskTest (.constant 1) w)) (everyMask T (transition index w.up b.up x.up))

theorem checks (T w b x:Term d) (v:Fin d→ℕ) (size:T.eval v=2^a):
    (checked T w b x).holds v ↔ Carries a (b.eval v) (x.eval v) (w.eval v):=by
  change (¬(maskTest (.constant 1) w).holds v) ∧ (everyMask _ _).holds v ↔ _
  rw [mask_correct _ _ _ (show (Term.constant 1).eval v=slots 0 from rfl),every _ _ _ size]
  change _↔(_=false ∧ _)
  apply and_congr
  · cases (w.eval v).testBit 0 <;>decide
  · apply forall_congr';intro j
    apply forall_congr';intro _
    simpa only [Term.lifted] using transition_ok index w.up b.up x.up (extend v (2^j)) (index_value v _)

def signTest (T b x:Term d):Test d:=.some_ ((Term.constant 2).times T)
  (.both (checked T.up index b.up x.up) (.neg (maskTest T.up index)))

theorem sign_ok (T b x:Term d) (v:Fin d→ℕ) (size:T.eval v=2^a):
    (signTest T b x).holds v ↔ partialDot (b.eval v) (x.eval v) a=false:=by
  change (∃w<_,(checked _ _ _ _).holds (extend v w) ∧ ¬(maskTest _ _).holds (extend v w))↔_
  have test (w:ℕ):(checked T.up index b.up x.up).holds (extend v w) ↔ Carries a (b.eval v) (x.eval v) w:=by
    simpa only [index_value,Term.lifted] using checks T.up index b.up x.up (extend v w) ((Term.lifted ..).trans size)
  have final_ (w:ℕ):(maskTest T.up index).holds (extend v w)↔w.testBit a=true:=by
    simpa only [index_value] using mask_correct T.up index (extend v w) (by rw [Term.lifted,slots_pow,size])
  constructor
  · rintro ⟨w,_,valid,off⟩
    have end_:=determined ((test w).mp valid) a le_rfl
    rw [final_,end_] at off;exact Bool.eq_false_iff.mpr off
  · intro off;obtain ⟨w,bounded,ok⟩:=carry_exists a (b.eval v) (x.eval v)
    refine ⟨w,by simpa only [Term.times_value,Term.eval,size] using bounded,(test w).mpr ok,?_⟩
    rw [final_,determined ok a le_rfl,off];decide

theorem sign_formula (T b x:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ) (B X:Fin (2^a))
    (size:T.eval v=2^a) (bb:b.eval v=B.val) (xx:x.eval v=X.val):
    Means (formula (signTest T b x)) v m dst (MarkerBatch.dot (MarkerBatch.encode B) (MarkerBatch.encode X)=0):=by
  apply equal (meaning _ v m dst)
  rw [sign_ok _ _ _ _ size,bb,xx,parity_sign]

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.sign_formula
