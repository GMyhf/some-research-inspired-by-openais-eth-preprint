import Paper7.CircuitOracleGatePrinterRoot

/-! The original source scanner, integer-root search, fixed-width
serialization, output storage and rewind fit one polynomial for each
fixed root exponent. No cost of the prospective solver enters it. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open Preparation ReductionLanguages

theorem field_poly {f b : ℕ→ℕ} (V : PolyBound f) (W : PolyBound b) :
    PolyBound (fun n=>fieldFee (f n) (b n)) := by
  have D : PolyBound (fun n=>BinaryCounter.digitFee (f n) (b n)) :=
    (((PolyBound.constant 1).add ((((PolyBound.constant 7).mul V).add (PolyBound.constant 2)).add (((PolyBound.constant 7).mul W).add (PolyBound.constant 2)))).add ((((((PolyBound.constant 8).mul V).add (PolyBound.constant 8)).mul W).add (PolyBound.constant 1)).add (((PolyBound.constant 10).mul V).add (PolyBound.constant 10))))
  exact ((((PolyBound.constant 7).mul W).add (PolyBound.constant 2)).add ((((PolyBound.constant 1).add D).mul W).add (PolyBound.constant 1)))

theorem polynomial (k : ℕ) : PolyBound (fullTime k) := by
  have N : PolyBound id := PolyBound.identity
  have W : PolyBound (Fields.root k) := N.dominated (RootMachine.at_most k)
  have B : PolyBound (fun n=>bits (Fields.root k n)) :=
    (W.add (PolyBound.constant 4)).dominated (fun n=>width_bound (Fields.root k n))
  have V := W.add (PolyBound.constant 3)
  have R := RootMachine.polynomial k
  have F := field_poly W B
  have G := field_poly (PolyBound.constant 1) B
  have M : PolyBound (fun n=>DynamicHeader.measureFee (Fields.root k n+3)) :=
    ((PolyBound.constant 1).add ((((PolyBound.constant 7).mul V).add (PolyBound.constant 2)).add (((((PolyBound.constant 8).mul V).add (PolyBound.constant 9)).mul V).add (PolyBound.constant 1))))
  have E : PolyBound (fun n=>measureFee (Fields.root k n+3)) :=
    (M.add ((((PolyBound.constant 3).mul B).add (PolyBound.constant 1)).add (PolyBound.constant 1)))
  have H : PolyBound (fun n=>headingFee (Fields.root k n) (bits (Fields.root k n))) :=
    (E.add ((PolyBound.constant 3).add (F.add (((((PolyBound.constant 2).mul W).add (PolyBound.constant 1)).add (PolyBound.constant 1)).add (G.add ((PolyBound.constant 1).add (PolyBound.constant 3)))))))
  have J : PolyBound (fun n=>initialFee (Fields.root k n)) :=
    ((((PolyBound.constant 7).mul W).add (PolyBound.constant 2)).add ((((PolyBound.constant 7).mul W).add (PolyBound.constant 2)).add (PolyBound.constant 4)))
  have U : PolyBound (fun n=>portFee n (Fields.root k n)) :=
    ((((PolyBound.constant 10).mul N).add (PolyBound.constant 3)).add ((((PolyBound.constant 10).mul N).add (PolyBound.constant 3)).add ((((PolyBound.constant 10).mul W).add (PolyBound.constant 3)).add ((PolyBound.constant 6).add (((((PolyBound.constant 7).mul N).add (PolyBound.constant 2)).add (((PolyBound.constant 5).mul N).add (PolyBound.constant 1))).add (PolyBound.constant 3))))))
  have L : PolyBound (fun n=>leadTime n (Fields.root k n)) :=
    (J.add (H.add U))
  have T : PolyBound (fun n=>wireTime (Fields.root k n)) :=
    ((((F.add (PolyBound.constant 4)).mul W).add (PolyBound.constant 1)).add F)
  have X : PolyBound (fun n=>fee n (Fields.root k n)) :=
    ((((L.add (PolyBound.constant 1)).add ((PolyBound.constant 2).mul N)).add (PolyBound.constant 1)).add T)
  have I : PolyBound (fun n=>initTime k n) :=
    (((((((PolyBound.constant 2).mul N).add (PolyBound.constant 1)).add (PolyBound.constant 1)).add (((PolyBound.constant 7).mul N).add (PolyBound.constant 2))).add (PolyBound.constant 1)).add R)
  have A : PolyBound (fun n=>actualTime k n) :=
    ((I.add (PolyBound.constant 1)).add X)
  exact ((A.add (((((PolyBound.constant 6).mul N).add (N.mul ((N.add (PolyBound.constant 4)).add (PolyBound.constant 2)))).add ((PolyBound.constant 4).mul (N.add (PolyBound.constant 4)))).add (PolyBound.constant 9))).add (PolyBound.constant 4))

theorem square (A : Word→Bool) (x : Input) : let q := output Stage.Square.width x
    Gates.File.read (Fields.bits q)=some ⟨Stage.Square.width x.1,Gates.one (sourceWord x) (Stage.Square.width x.1)⟩ ∧
    ((∃y,(Gates.one (sourceWord x) (Stage.Square.width x.1)).value A y=true) ↔ language A Stage.Square.width x) := by
  dsimp only
  rw [output,Fields.bits_word,Gates.File.read_exact]
  exact ⟨rfl,Gates.one_decision A Stage.Square.width x⟩

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.polynomial
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.square
