import Paper7.CircuitOracleGatePrinterSquareLower
import Paper7.CircuitOracleWidthReaderNumber

/-! Bound every emitted field and physical loop for arbitrary
polynomially bounded widths supplied to the single-gate serializer. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open Preparation ReductionLanguages Filter

theorem emission_poly {w : ℕ→ℕ} (W : PolyBound w) : PolyBound (fun n=>fee n (w n)) := by
  have N : PolyBound id := PolyBound.identity
  have B : PolyBound (fun n=>bits (w n)) :=
    (W.add (PolyBound.constant 4)).dominated (fun n=>width_bound (w n))
  have V := W.add (PolyBound.constant 3)
  have F := field_poly W B
  have G := field_poly (PolyBound.constant 1) B
  have M : PolyBound (fun n=>DynamicHeader.measureFee (w n+3)) :=
    ((PolyBound.constant 1).add ((((PolyBound.constant 7).mul V).add (PolyBound.constant 2)).add (((((PolyBound.constant 8).mul V).add (PolyBound.constant 9)).mul V).add (PolyBound.constant 1))))
  have E : PolyBound (fun n=>measureFee (w n+3)) :=
    (M.add ((((PolyBound.constant 3).mul B).add (PolyBound.constant 1)).add (PolyBound.constant 1)))
  have H : PolyBound (fun n=>headingFee (w n) (bits (w n))) :=
    (E.add ((PolyBound.constant 3).add (F.add (((((PolyBound.constant 2).mul W).add (PolyBound.constant 1)).add (PolyBound.constant 1)).add (G.add ((PolyBound.constant 1).add (PolyBound.constant 3)))))))
  have J : PolyBound (fun n=>initialFee (w n)) :=
    ((((PolyBound.constant 7).mul W).add (PolyBound.constant 2)).add ((((PolyBound.constant 7).mul W).add (PolyBound.constant 2)).add (PolyBound.constant 4)))
  have U : PolyBound (fun n=>portFee n (w n)) :=
    ((((PolyBound.constant 10).mul N).add (PolyBound.constant 3)).add ((((PolyBound.constant 10).mul N).add (PolyBound.constant 3)).add ((((PolyBound.constant 10).mul W).add (PolyBound.constant 3)).add ((PolyBound.constant 6).add (((((PolyBound.constant 7).mul N).add (PolyBound.constant 2)).add (((PolyBound.constant 5).mul N).add (PolyBound.constant 1))).add (PolyBound.constant 3))))))
  have L : PolyBound (fun n=>leadTime n (w n)) :=
    (J.add (H.add U))
  have T : PolyBound (fun n=>wireTime (w n)) :=
    ((((F.add (PolyBound.constant 4)).mul W).add (PolyBound.constant 1)).add F)
  exact ((((L.add (PolyBound.constant 1)).add ((PolyBound.constant 2).mul N)).add (PolyBound.constant 1)).add T)

theorem thin_polynomial {w : ℕ→ℕ} (H : Stage.Thin.Hypotheses w) : PolyBound w := by
  obtain ⟨K,wide⟩:=eventually_atTop.1 (Stage.Thin.width_le H)
  apply (PolyBound.identity.add (PolyBound.constant (w K))).dominated
  intro n
  change w n≤n+w K
  by_cases big : K≤n
  · exact (wide n big).trans (Nat.le_add_right n _)
  · exact (H.mono (by omega : n≤K)).trans (Nat.le_add_left _ _)

theorem parser_poly {w : ℕ→ℕ} (W : PolyBound w) :
    PolyBound (fun n=>WidthReader.price (w n) (Fields.width (w n))) := by
  have B : PolyBound (fun n=>Fields.width (w n)) :=
    (W.add (PolyBound.constant 1)).dominated (fun n=>Nat.add_le_add_right (Nat.log2_le_self (w n)) 1)
  exact (((B.add (PolyBound.constant 1)).add (PolyBound.constant 1)).add
    (B.mul ((((PolyBound.constant 10).mul W).add (PolyBound.constant 5)).add (PolyBound.constant 2))))

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.emission_poly
