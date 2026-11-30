import Paper7.OrdinaryMenuOrderedCount
import Paper7.OrdinaryMenuPaddedOwnedInterfaces

/-! The four output interfaces for the count of the chronological ordinary
file. The common-word source and its owner equality are the objects supplied
by `OrderedSeparate.printed_separate`. The numerical owner and every group
function are preserved when transporting the count identity. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedInterfaces
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts
open OrdinaryMenuCore.Padded TwoPrinted WordRestriction PermissionDegree
open MvPolynomial SharedCircuit
open scoped Classical BigOperators

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)
  {b u t d : ℕ} {A O L F : Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field L] [Field F]
  (s : Source p.N b p.k u A)
  (word : Port p.N p.k → HeavyWords.Word u A)
  (owned : ∀i,word (pin s i)=s.words i.2)
  (coord : Fin t → Fin (u+1))
  (family : (j : Fin t) → (a : A) →
    ({i : Port p.N p.k // word i (coord j)=a} → Bool) → L)
  (large : 2≤p.N)
  (φ : O →+* L) (ψ : O →+* F) (injective : Function.Injective φ)
  (out : PermissionDegree.Input p.N p.k → O)

include owned large injective in
theorem polynomial (P : MvPolynomial (Fin t) L) (degree : P.totalDegree≤d)
    (formula : ∀x y,φ (out (setting s x y))=
      eval (entrances word coord family (setting s x y)) P) :
    (((2:F)=0) → OwnedInterfaces.Parity s (OrderedCount.answer p fixed) (ψ∘out) →
      2^b≤(t+d).choose d) ∧
    (OwnedInterfaces.Promised s (OrderedCount.answer p fixed) (ψ∘out) →
      b.choose (b/2)≤(t+d).choose d) :=
  OwnedInterfaces.polynomial s (0:Fin p.N)
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed)
    word owned coord family large φ ψ injective out P degree formula

include owned large injective in
theorem dag {n : ℕ} (program : Program (ArithGate (Fin t) L) n) (i : Fin n)
    (formula : ∀x y,φ (out (setting s x y))=
      program.values (entrances word coord family (setting s x y)) i) :
    let degree:=2^program.run mulLayer i
    (((2:F)=0) → OwnedInterfaces.Parity s (OrderedCount.answer p fixed) (ψ∘out) →
      2^b≤(t+degree).choose degree) ∧
    (OwnedInterfaces.Promised s (OrderedCount.answer p fixed) (ψ∘out) →
      b.choose (b/2)≤(t+degree).choose degree) :=
  OwnedInterfaces.dag s (0:Fin p.N)
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed)
    word owned coord family large φ ψ injective out program i formula

include owned large in
theorem final_bit
    (family : (j : Fin t) → (a : A) →
      ({i : Port p.N p.k // word i (coord j)=a} → Bool) → PermissionBitPrice.Word d)
    (weight : Fin t → PermissionBitPrice.Word d) :
    (OwnedInterfaces.Parity s (OrderedCount.answer p fixed)
      (PermissionBitPrice.output word coord family weight) →
      2^b≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)) ∧
    (OwnedInterfaces.Promised s (OrderedCount.answer p fixed)
      (PermissionBitPrice.output word coord family weight) →
      b.choose (b/2)≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)) :=
  OwnedInterfaces.final_bit s (0:Fin p.N)
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed)
    word owned coord large family weight

include owned large injective in
theorem unit_divisions
    (family : (j : Fin t) → (a : A) →
      ({i : Port p.N p.k // word i (coord j)=a} → Bool) → O)
    (trace : RationalCircuit.Trace (Fin t) O)
    (correct : ∀x y : PermissionUnitPrice.Slice b,∃v : O,
      UnitCircuit.run (RingHom.id O) trace
        (entrances word coord family (PermissionUnitPrice.grid s x y))=some v ∧
      ψ v=(OrderedCount.answer p fixed (PermissionUnitPrice.grid s x y):F))
    (degree : (UnitCircuit.num trace).totalDegree≤d) :
    (UnitCircuit.compile trace.program).length≤4*trace.length+1 ∧
      (φ.mapMatrix (PermissionUnitPrice.numerator s word coord family trace)).rank=b.choose (b/2) ∧
      b.choose (b/2)≤(t+d).choose d :=
  OwnedInterfaces.unit_divisions s (0:Fin p.N)
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed)
    word owned coord large φ ψ injective family trace correct degree

end Paper7.OrdinaryMenuPublic.OrderedInterfaces
#print axioms Paper7.OrdinaryMenuPublic.OrderedInterfaces.polynomial
#print axioms Paper7.OrdinaryMenuPublic.OrderedInterfaces.dag
#print axioms Paper7.OrdinaryMenuPublic.OrderedInterfaces.final_bit
#print axioms Paper7.OrdinaryMenuPublic.OrderedInterfaces.unit_divisions
