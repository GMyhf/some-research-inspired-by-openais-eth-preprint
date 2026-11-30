import Paper7.GlobalParityOrdinaryFour
import Paper7.GlobalParityParameterFrame
import Paper7.NativeUnaryHeaderFormula
import Paper7.PermissionBareRecordAtoms
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.WordMemoryPublicDyadic

/-! The printed header is recovered by scans: the first delimiter
gives the actual public length, the original fixed polynomial gives
the private width, and a bounded odd-divisor test picks its least
sufficient dyadic extension degree. -/
noncomputable section
namespace Paper7.GlobalParityTrialHeader
open GlobalParityBinaryTower GlobalParityOrdinary WordSimulation WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public MultiTape.BooleanTree
open PermissionBareRecordRelation PermissionBarePhysicalField NativePhysicalSlots.Stream
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def budget (c e:ℕ) (a:Term k):Term k:=(Term.constant c).times (UniformTableau.Fixed.power (a.plus (.constant 1)) e)
theorem budget_ (c e:ℕ) (a:Term k) (v:Fin k→ℕ):(budget c e a).eval v=c*(a.eval v+1)^e:=by
  simp only [budget,Term.times_value,UniformTableau.Fixed.power_value,Term.plus,Term.eval,Bin.eval]
def head_ (L t:Term k):Rel k:=.and (.pure_ (less t L)) (embed (NativeUnaryHeader.test t))
theorem first_ (L t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U:ℕ) (limit:L.eval v≤U):
    (head_ L t).holds v m U↔t.eval v<L.eval v ∧ NativeUnaryHeader.headed m (t.eval v):=by
  change ((less t L).holds v ∧ _)↔_
  rw [less_];constructor
  · rintro ⟨lt,h⟩;refine ⟨lt,(NativeUnaryHeader.tested t v m).mp ?_⟩
    exact (embedded _ _ _ _ (NativeUnaryHeader.safe _ _ _ (lt.trans_le limit))).mp h
  · rintro ⟨lt,h⟩;refine ⟨lt,(embedded _ _ _ _ (NativeUnaryHeader.safe _ _ _ (lt.trans_le limit))).mpr ?_⟩
    exact (NativeUnaryHeader.tested t v m).mpr h
def scale_ (w t:Term k):Rel k:=
  let q:=w.plus (.constant 1)
  .pure_ (.both (dyadicTest t) (.both (.eq (q.minus t) (.constant 0)) (less t ((Term.constant 2).times q))))
theorem chosen (w t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ):
    (scale_ w t).holds v m cap↔t.eval v=width (trialLevel (w.eval v)):=by
  let n:=w.eval v;let h:=trialLevel n;let q:=n+1
  have dy:dyadic (width h):=by rw [dimension,←slots_pow];exact dyadic_slots _
  obtain ⟨lo,hi⟩:=widths q (Nat.succ_pos _)
  simp only [scale_,Rel.holds,Public.Test.holds,tested_width,less_,Term.minus,Term.plus,Term.times_value,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le]
  exact ⟨fun ⟨p,l,r⟩=>unique_scale p dy l r lo hi,fun z=>z ▸ ⟨dy,lo,hi⟩⟩
#print axioms chosen
end Paper7.GlobalParityTrialHeader
end
