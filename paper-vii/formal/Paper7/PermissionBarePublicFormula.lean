import Paper7.AlgebraPermissionExposedPackingFormula
import Paper7.WordMemoryPublicBinary

/-! Public bounded arithmetic and RAM predicates can be used in the
same Boolean row program. Each arithmetic quantifier expands to its
ordinary finite public loop before evaluation. -/
namespace Paper7.PermissionBarePublicFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedPackingFormula Public
open WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace

def formula:{k:ℕ}→Test k→Formula k
  | _,.eq x y=>eqF x y
  | _,.neg p=>.same false (formula p)
  | _,.both p q=>.binary (· && ·) (formula p) (formula q)
  | _,.some_ b p=>.any b (formula p)

theorem meaning (p:Test k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ):Means (formula p) v m dst (p.holds v):=by
  induction p with
  | eq x y=>exact eq_checked x y v m dst
  | neg p ih=>exact negative _ (ih v)
  | both p q hp hq=>exact both _ _ (hp v) (hq v)
  | some_ b p ih=>exact any_ b _ v m dst _ (fun i _=>ih (extend v i))

def iff_ (p q:Test k):Test k:=.both (.neg (.both p (.neg q))) (.neg (.both q (.neg p)))
theorem iff_ok (p q:Test k) (v:Fin k→ℕ):(iff_ p q).holds v ↔ (p.holds v↔q.holds v):=by
  simp only [iff_,Test.holds];tauto

def xor_ (p q:Test k):Test k:=.neg (iff_ p q)
theorem xor_ok (p q:Test k) (v:Fin k→ℕ):(xor_ p q).holds v ↔ ¬(p.holds v↔q.holds v):=by
  change (¬(iff_ p q).holds v)↔_;rw [iff_ok]

def digit (mask number:Term k):Formula k:=formula (maskTest mask number)
theorem digit_ok (mask number:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst j:ℕ) (h:mask.eval v=2^j):
    Means (digit mask number) v m dst ((number.eval v).testBit j=true):=
  equal (meaning _ v m dst) (mask_correct _ _ _ (by rwa [slots_pow]))

end Paper7.PermissionBarePublicFormula
#print axioms Paper7.PermissionBarePublicFormula.digit_ok
