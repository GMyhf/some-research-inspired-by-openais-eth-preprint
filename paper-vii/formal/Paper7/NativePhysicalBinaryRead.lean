import Paper7.PermissionBarePhysicalArithmetic
import Paper7.AlgebraPermissionExposedPublicPowers
import Paper7.FinitePrecisionUniversalBits
import Paper7.CircuitEncodingFields
import Paper7.NativeBinaryMemory

/-! Test a candidate against an original compact big-endian field.
The mask for each bit is retrieved from an actual bounded doubling
grid, including the case where the candidate vanishes in all higher bits. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionExposedPublicPowers WordSimulation.Bitonic.PublicTrace

def Powers (m:ℤ→Bool) (base limit cap:ℕ):Prop:=
  ∀i≤limit,∀h≤limit,site base limit i h<cap ∧ m (site base limit i h)=decide (h=2^i)

def magnitudeBit (b u i x:Term k):Rel k:=
  .ex (u.plus (.constant 1)) (.and (.read (addr b.up u.up i.up index)) (.pure_ (maskTest index x.up)))

theorem at_magnitude (b u i x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (row:i.eval v≤u.eval v) (size:x.eval v≤u.eval v):
    (magnitudeBit b u i x).holds v m C ↔ (x.eval v).testBit (i.eval v)=true:=by
  let U:=u.eval v;let I:=i.eval v;let X:=x.eval v
  change (∃h<U+1,((addr b.up u.up i.up index).eval (extend v h)<C ∧ _) ∧ _ )↔_
  have location (h:ℕ):(addr b.up u.up i.up index).eval (extend v h)=site (b.eval v) U I h:=by
    rw [loc,Term.lifted,Term.lifted,Term.lifted,index_value]
  have yes (h:ℕ) (eq:h=2^I):(maskTest index x.up).holds (extend v h)↔X.testBit I=true:=by
    apply Iff.trans (mask_correct index x.up (extend v h) (j:=I) (by rw [index_value,WordSimulation.Bitonic.slots_pow];exact eq))
    rw [Term.lifted]
  constructor
  · rintro ⟨h,bound,⟨_,hit⟩,bit⟩
    rw [location, (grid I row h (by omega)).2] at hit
    exact (yes h (of_decide_eq_true hit)).mp bit
  · intro bit
    have small:2^I≤U:=by
      by_contra! large
      have zero:=Nat.testBit_lt_two_pow (show X<2^I from lt_of_le_of_lt size large)
      exact Bool.noConfusion (zero.symm.trans bit)
    refine ⟨2^I,Nat.lt_succ_of_le small,⟨?_,?_⟩,(yes _ rfl).mpr bit⟩
    · rw [location];exact (grid I row _ small).1
    · rw [location,(grid I row _ small).2];exact decide_eq_true rfl

def agrees (p q:Rel k):Rel k:=.and (.or (.not p) q) (.or (.not q) p)
theorem agrees_ (p q:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (agrees p q).holds v m C↔(p.holds v m C↔q.holds v m C):=by
  classical
  change (¬_∨_)∧(¬_∨_)↔_;tauto

def numeral (b u a w x:Term k):Rel k:=
  .not (.ex w (.not (agrees (.read (a.up.plus index))
    (magnitudeBit b.up u.up ((w.up.minus (.constant 1)).minus index) x.up))))

theorem checked (b u a w x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C z:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (wide:w.eval v≤u.eval v) (size:x.eval v≤u.eval v)
    (room:a.eval v+w.eval v≤C) (yfit:z<2^w.eval v) (xfit:x.eval v<2^w.eval v)
    (actual:view m (a.eval v) (w.eval v)=CircuitEncoding.Code.field (w.eval v) z):
    (numeral b u a w x).holds v m C↔z=x.eval v:=by
  let W:=w.eval v;let A:=a.eval v;let X:=x.eval v
  have one (i:Fin W):m (A+i.val:ℕ)=FiniteThreshold.digits W z i:=view_field m A W _ actual i
  have component (i:Fin W):
      (agrees (.read (a.up.plus index)) (magnitudeBit b.up u.up ((w.up.minus (.constant 1)).minus index) x.up)).holds
        (extend v i.val) m C ↔ FiniteThreshold.digits W z i=FiniteThreshold.digits W X i:=by
    have j:((w.up.minus (.constant 1)).minus index).eval (extend v i.val)=W-1-i.val:=by
      simp only [Term.minus,Term.eval,Bin.eval,Term.lifted,index_value];rfl
    have gr:Powers m (b.up.eval (extend v i.val)) (u.up.eval (extend v i.val)) C:=by simpa only [Term.lifted] using grid
    have num:=at_magnitude b.up u.up ((w.up.minus (.constant 1)).minus index) x.up (extend v i.val) m C gr
      (by rw [j,Term.lifted];omega) (by simpa only [Term.lifted] using size)
    rw [agrees_,num,j,Term.lifted,←UniversalGenerator.digits_bit W X xfit i]
    change ((a.up.eval (extend v i.val)+index.eval (extend v i.val)<C ∧ m (a.up.eval (extend v i.val)+index.eval (extend v i.val):ℕ)=true)↔_)↔_
    rw [Term.lifted,index_value,show a.eval v=A from rfl,one,and_iff_right (by have:=i.isLt;omega)]
    exact Bool.eq_iff_iff.symm
  change (¬∃j<W,¬_)↔_
  constructor
  · intro h;have e:FiniteThreshold.digits W z=FiniteThreshold.digits W X:=by
      funext i;apply (component i).mp;by_contra bad;exact h ⟨i.val,i.isLt,bad⟩
    have eq:=congrArg FiniteThreshold.number e
    rwa [FiniteThreshold.number_digits W z yfit,FiniteThreshold.number_digits W X xfit] at eq
  · rintro h ⟨i,hi,bad⟩;exact bad ((component ⟨i,hi⟩).mpr (congrArg (fun q=>FiniteThreshold.digits W q ⟨i,hi⟩) h))

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.checked
