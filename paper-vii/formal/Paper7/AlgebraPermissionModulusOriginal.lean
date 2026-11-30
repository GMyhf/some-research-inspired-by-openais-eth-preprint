import Paper7.AlgebraPermissionModulusFlag
import Paper7.AlgebraPermissionModulusWinner

/-! Identify the actual degree from the edge count and return one
coefficient of the same first monic irreducible at every address,
including its leading coefficient. -/
namespace Paper7.PermissionModulusOriginal
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate PermissionModulusFold
  PermissionModulusTest PermissionModulusWinner PermissionModulusSchedule PermissionModulusFlag PermissionModulusFactor
  QuadraticVerifier.RankReduction.Tape
def number (s:ℕ):ℕ:=winner (degree s) (count s) (capacity s).2.2.1 (capacity s).1
noncomputable def original (s:ℕ):=PermissionModulusWords.monic (degree s) (number s)
theorem irreducible (s:ℕ):Irreducible (original s):=(winner_spec (degree s) (count s) _ _).2
theorem degrees (s:ℕ):(original s).natDegree=4*Nat.clog 2 (max 2 s):=PermissionModulusWords.monic_degree _ _
def value (s k:ℕ):Bool:=fold (· || ·) false (fun L=>flag s L &&
  (if k=4*L then true else emit (4*L) (count s) k)) (s+3)
theorem value_ (s k:ℕ):value s k=bit ((original s).coeff k):=by
  rw [original,←monic_bit]
  apply Bool.eq_iff_iff.mpr
  rw [value,some_]
  have bound:log_ s≤s+2:=(bounds s).2.2.2
  have emitted_:=emitted (degree s) (count s) k (capacity s).2.2.1 (capacity s).1
  constructor
  · rintro ⟨L,lim,hit⟩;simp only [Bool.and_eq_true] at hit
    obtain ⟨select,bit'⟩:=hit
    obtain rfl: L=log_ s:=(flag_exact s L (by omega)).mp select
    change (if k=degree s then true else emit (degree s) (count s) k)=true at bit'
    rw [emitted_] at bit';exact bit'
  · intro desired;refine ⟨log_ s,by omega,?_⟩
    rw [Bool.and_eq_true];refine ⟨(flag_exact s _ bound).mpr rfl,?_⟩
    change (if k=degree s then true else emit (degree s) (count s) k)=true
    rw [emitted_];exact desired

def passDegreeT (s L k:Term h):Test h:=
  let e:=(Term.constant 4).times L
  .binary (· && ·) (flagT s L) (.branch k e (.fixed true) (emitT (widthT s) e (countT s) k))
def testT (s k:Term h):Test h:=.sweep (s.plus (.constant 3)) (· || ·) false (passDegreeT s.up index k.up)

theorem typed (s L k:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (width (s.eval v)) (count (s.eval v)) raw)
    (limit:L.eval v≤s.eval v+2):
    Correct (passDegreeT s L k) v (PermissionModulusDigits.dest (width (s.eval v)) (count (s.eval v))) raw
      (flag (s.eval v) (L.eval v) && (if k.eval v=4*L.eval v then true else emit (4*L.eval v) (count (s.eval v)) (k.eval v))) :=by
  apply PermissionModulusTest.pair _ (flag_code s L v raw data limit)
  let e:Term h:=(Term.constant 4).times L
  have eq:e.eval v=4*L.eval v:=by rw [Term.times_value];rfl
  apply branch
  · intro hit
    have hw:k.eval v=4*L.eval v:=hit.trans eq
    rw [if_pos hw];exact yes true v _ raw
  · intro miss
    have hw:k.eval v≠4*L.eval v:=fun hit=>miss (hit.trans eq.symm)
    rw [if_neg hw]
    have got:=PermissionModulusWinner.full (widthT s) e (countT s) k v raw (by simpa only [width_value,count_value] using data)
      (by rw [width_value,eq];exact Nat.mul_le_mul_left 4 limit)
    simpa only [width_value,count_value,eq] using got
theorem chosen_bit (s k:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (width (s.eval v)) (count (s.eval v)) raw):
    Correct (testT s k) v (PermissionModulusDigits.dest (width (s.eval v)) (count (s.eval v))) raw (bit ((original (s.eval v)).coeff (k.eval v))):=by
  rw [←value_];apply sweep;intro L hl
  have eq:(s.plus (.constant 3)).eval v=s.eval v+3:=rfl
  rw [eq] at hl
  have got:=typed s.up index k.up (extend v L) raw (by simpa only [Term.lifted] using data)
    (by rw [idx,Term.lifted];omega)
  simpa only [Term.lifted,idx] using got
#print axioms irreducible
#print axioms chosen_bit
end Paper7.PermissionModulusOriginal
