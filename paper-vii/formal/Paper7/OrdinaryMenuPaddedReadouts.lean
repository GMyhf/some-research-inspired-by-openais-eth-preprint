import Paper7.OrdinaryMenuPaddedDLayouts
import Paper7.AlgebraPermissionUnitPrice
import Paper7.AlgebraPermissionBitPrice

/-! Polynomial, shared-DAG, legal unit-division and final-bit readouts
are measured against the actual padded ordinary count. The restriction
and every supplied group value are unchanged by this identification. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open PhysicalCells TwoPrinted WordRestriction PermissionDegree MvPolynomial SharedCircuit
open scoped Classical BigOperators
variable {N k u t d fresh:ℕ} {A O L F:Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field L] [Field F]
  (s:Source N k (printedK N) u A) (root:Fin N) (fixed:Fin fresh→Bool)

def Parity (observe:Input N (printedK N)→F):Prop:=∀x y:Side k,
  observe (setting s x y)=(ordinaryCount root fixed (setting s x y):F)
def Promised (observe:Input N (printedK N)→F):Prop:=
  ∀x y:DecisionMinor.Slice (Fin k) (k/2),
    let input:=setting s (DecisionMinor.bits x) (DecisionMinor.bits y)
    observe input=(ordinaryCount root fixed input:F)

omit [Fintype A] [DecidableEq A] in
theorem parity_original (observe:Input N (printedK N)→F):
    Parity s root fixed observe ↔ PermissionDegree.Parity s root observe:=by
  simp only [Parity,PermissionDegree.Parity,count_is_original]
omit [Fintype A] [DecidableEq A] in
theorem promised_original (observe:Input N (printedK N)→F):
    Promised s root fixed observe ↔ PermissionDegree.Promised s root observe:=by
  simp only [Promised,PermissionDegree.Promised,count_is_original]

variable (word:CopyCuts.Port N (printedK N)→HeavyWords.Word u A)
  (owned:∀p,word (pin s p)=s.words p.2) (coord:Fin t→Fin (u+1))
  (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→L)
  (large:2≤N) (φ:O→+*L) (ψ:O→+*F) (injective:Function.Injective φ)
  (out:Input N (printedK N)→O)

include owned large injective in
theorem polynomial (P:MvPolynomial (Fin t) L) (degree:P.totalDegree≤d)
    (formula:∀x y,φ (out (setting s x y))=eval (entrances word coord family (setting s x y)) P):
    (((2:F)=0)→Parity s root fixed (ψ∘out)→2^k≤(t+d).choose d) ∧
      (Promised s root fixed (ψ∘out)→k.choose (k/2)≤(t+d).choose d):=by
  simpa only [parity_original,promised_original] using
    PermissionDegree.original s word owned coord family root large φ ψ injective out P degree formula

include owned large injective in
theorem dag {n:ℕ} (p:Program (ArithGate (Fin t) L) n) (i:Fin n)
    (formula:∀x y,φ (out (setting s x y))=p.values (entrances word coord family (setting s x y)) i):
    let degree:=2^p.run mulLayer i
    (((2:F)=0)→Parity s root fixed (ψ∘out)→2^k≤(t+degree).choose degree) ∧
      (Promised s root fixed (ψ∘out)→k.choose (k/2)≤(t+degree).choose degree):=by
  simpa only [parity_original,promised_original] using
    PermissionDegree.circuit s word owned coord family root large φ ψ injective out p i formula

include owned large in
theorem final_bit
    (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→PermissionBitPrice.Word d)
    (weight:Fin t→PermissionBitPrice.Word d):
    (Parity s root fixed (PermissionBitPrice.output word coord family weight)→
      2^k≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)) ∧
    (Promised s root fixed (PermissionBitPrice.output word coord family weight)→
      k.choose (k/2)≤PermissionBitPrice.capacity (PermissionBitPrice.terms t d) (2^d)):=by
  simpa only [parity_original,promised_original] using
    PermissionBitPrice.original s word owned coord family weight root large

include owned large injective in
theorem unit_divisions
    (family:(j:Fin t)→(a:A)→({p:CopyCuts.Port N (printedK N)//word p (coord j)=a}→Bool)→O)
    (τ:RationalCircuit.Trace (Fin t) O)
    (correct:∀x y:PermissionUnitPrice.Slice k,∃v:O,
      UnitCircuit.run (RingHom.id O) τ (entrances word coord family (PermissionUnitPrice.grid s x y))=some v ∧
      ψ v=(ordinaryCount root fixed (PermissionUnitPrice.grid s x y):F))
    (degree:(UnitCircuit.num τ).totalDegree≤d):
    (UnitCircuit.compile τ.program).length≤4*τ.length+1 ∧
      (φ.mapMatrix (PermissionUnitPrice.numerator s word coord family τ)).rank=k.choose (k/2) ∧
      k.choose (k/2)≤(t+d).choose d:=by
  apply PermissionUnitPrice.original s word owned coord family τ root large φ ψ injective
  · simpa only [count_is_original] using correct
  · exact degree

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.polynomial
#print axioms Paper7.OrdinaryMenuCore.Padded.dag
#print axioms Paper7.OrdinaryMenuCore.Padded.final_bit
#print axioms Paper7.OrdinaryMenuCore.Padded.unit_divisions
