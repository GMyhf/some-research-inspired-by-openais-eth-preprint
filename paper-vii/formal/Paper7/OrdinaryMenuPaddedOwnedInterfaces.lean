import Paper7.OrdinaryMenuPaddedOwnedSource
import Paper7.AlgebraPermissionUnitPrice
import Paper7.AlgebraPermissionBitPrice

/-! Polynomial, shared-DAG, legal unit-division and final-bit readouts
for a true permission-host count. Only the proved count correspondence is
transported; the actual owner maps and group values remain the same. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces
open PhysicalCells TwoPrinted WordRestriction PermissionDegree MvPolynomial SharedCircuit CopyCuts
open scoped Classical BigOperators
variable {N k u t d:ℕ} {A O L F:Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field L] [Field F]
  (s:Source N k (printedK N) u A) (root:Fin N)
  (value:Input N (printedK N)→ℕ) (same:∀a,value a=countCNF root a)

def Parity (observe:Input N (printedK N)→F):Prop:=∀x y:Side k,
  observe (setting s x y)=(value (setting s x y):F)
def Promised (observe:Input N (printedK N)→F):Prop:=
  ∀x y:DecisionMinor.Slice (Fin k) (k/2),
    let input:=setting s (DecisionMinor.bits x) (DecisionMinor.bits y)
    observe input=(value input:F)

omit [Fintype A] [DecidableEq A] in
include same in
theorem parity_original (observe:Input N (printedK N)→F):
    Parity s value observe ↔ PermissionDegree.Parity s root observe:=by
  simp only [Parity,PermissionDegree.Parity,same]
omit [Fintype A] [DecidableEq A] in
include same in
theorem promised_original (observe:Input N (printedK N)→F):
    Promised s value observe ↔ PermissionDegree.Promised s root observe:=by
  simp only [Promised,PermissionDegree.Promised,same]

variable (word:CopyCuts.Port N (printedK N)→HeavyWords.Word u A)
  (owned:∀p,word (pin s p)=s.words p.2) (coord:Fin t→Fin (u+1))
  (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→L)
  (large:2≤N) (φ:O→+*L) (ψ:O→+*F) (injective:Function.Injective φ)
  (out:Input N (printedK N)→O)

include owned large injective same in
theorem polynomial (P:MvPolynomial (Fin t) L) (degree:P.totalDegree≤d)
    (formula:∀x y,φ (out (setting s x y))=eval (entrances word coord family (setting s x y)) P):
    (((2:F)=0)→Parity s value (ψ∘out)→2^k≤(t+d).choose d) ∧
      (Promised s value (ψ∘out)→k.choose (k/2)≤(t+d).choose d):=by
  simpa only [Parity,Promised,PermissionDegree.Parity,PermissionDegree.Promised,same] using
    PermissionDegree.original s word owned coord family root large φ ψ injective out P degree formula

include owned large injective same in
theorem dag {n:ℕ} (p:Program (ArithGate (Fin t) L) n) (i:Fin n)
    (formula:∀x y,φ (out (setting s x y))=p.values (entrances word coord family (setting s x y)) i):
    let degree:=2^p.run mulLayer i
    (((2:F)=0)→Parity s value (ψ∘out)→2^k≤(t+degree).choose degree) ∧
      (Promised s value (ψ∘out)→k.choose (k/2)≤(t+degree).choose degree):=by
  simpa only [Parity,Promised,PermissionDegree.Parity,PermissionDegree.Promised,same] using
    PermissionDegree.circuit s word owned coord family root large φ ψ injective out p i formula

include owned large same in
theorem final_bit
    (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→PermissionBitPrice.Word d)
    (weight:Fin t→PermissionBitPrice.Word d):
    (Parity s value (PermissionBitPrice.output word coord family weight)→
      2^k≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)) ∧
    (Promised s value (PermissionBitPrice.output word coord family weight)→
      k.choose (k/2)≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)):=by
  simpa only [Parity,Promised,PermissionDegree.Parity,PermissionDegree.Promised,same] using
    PermissionBitPrice.original s word owned coord family weight root large

include owned large injective same in
theorem unit_divisions
    (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→O)
    (τ:RationalCircuit.Trace (Fin t) O)
    (correct:∀x y:PermissionUnitPrice.Slice k,∃v:O,
      UnitCircuit.run (RingHom.id O) τ (entrances word coord family (PermissionUnitPrice.grid s x y))=some v ∧
      ψ v=(value (PermissionUnitPrice.grid s x y):F))
    (degree:(UnitCircuit.num τ).totalDegree≤d):
    (UnitCircuit.compile τ.program).length≤4*τ.length+1 ∧
      (φ.mapMatrix (PermissionUnitPrice.numerator s word coord family τ)).rank=k.choose (k/2) ∧
      k.choose (k/2)≤(t+d).choose d:=by
  apply PermissionUnitPrice.original s word owned coord family τ root large φ ψ injective
  · simpa only [same] using correct
  · exact degree

end Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces.polynomial
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces.dag
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces.final_bit
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedInterfaces.unit_divisions
