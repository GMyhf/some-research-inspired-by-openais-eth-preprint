import Paper7.OrdinaryMenuLiteralNames
import Paper7.OrdinaryMenuDigitFiles
import Paper7.NativeValueCNFRootVerify
import Paper7.NativeValueCountAddresses

/-! An inactive permission host has boundedly many variables. Its same
ordinary indexed CNF is counted directly, including its unused names.
The empty assignment is visited once at width zero. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.SmallCount
open LiteralFiles NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle
open MainUniform.Numbers WordClass.Physical CircuitLanguages CircuitLanguages.Preparation
open FiniteThreshold DefinitionalCNF
open scoped Classical
attribute [local irreducible] Prints Computes

def order (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) where
  toFun j := digits n j.val
  invFun x := ⟨number x, number_lt x⟩
  left_inv j := Fin.ext (number_digits n j.val j.isLt)
  right_inv x := number_injective n (number_digits n (number x) (number_lt x))

def flag (p : Formula) (i : Fin (2^p.n)) : Bool := CNFRoot.accepts ⟨p, order p.n i⟩
def models (p : Formula) : ℕ := Fintype.card {x : Fin p.n → Bool // Holds p.F x}

theorem slots_count (p : Formula) : (NativePhysicalSlots.slots (flag p)).length = models p := by
  let e : {i : Fin (2^p.n) // flag p i = true} ≃ {x : Fin p.n → Bool // Holds p.F x} :=
    (order p.n).subtypeEquiv (fun i => CNFRoot.accepted ⟨p, order p.n i⟩)
  rw [← MaskFiles.count]
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)

abbrev Small (B : ℕ) := {p : Formula // p.n ≤ B}
def src {B : ℕ} (p : Small B) : Files.Word := source p.val
def visits {B : ℕ} (p : Small B) : ℕ := 2^p.val.n

theorem counted (B : ℕ) : Num src (fun p : Small B => models p.val) := by
  let n := fun p : Small B => p.val.n
  have width : Num src n := n_.reindex (Subtype.val : Small B → Formula)
  have size_ : Num src (visits (B:=B)) :=
    DigitFiles.power (fun p => Nat.pow_le_pow_right (by decide : 0 < 2) p.property)
      width (constant src (tally (2^B)))
  let at_ := indexed src (visits (B:=B))
  let q := fun i : At (visits (B:=B)) => i.1.val
  let asn := fun i : At (visits (B:=B)) => (⟨q i, order (q i).n i.2⟩ : CNFRoot.Assignment)
  have name : Num at_ (fun i => (q i).n) := (copy at_).first.then_ (width.reindex Sigma.fst)
  have source0 : Prints at_ (fun i => CNFRoot.source (q i)) :=
    name.successor.both (copy at_).first.second
  have xs : Prints at_ (fun i => List.ofFn (order (q i).n i.2)) :=
    binaryId at_ (fun i => (q i).n) (fun i => i.2.val) name (copy at_).second (fun i => i.2.isLt)
  have one : Flag at_ (fun i => flag (q i) i.2) :=
    (source0.both xs).then_ (CNFRoot.verifier.reindex asn)
  let yes := fun p : Small B => flag p.val
  have bank := vector src (visits (B:=B)) yes size_ one
  exact (MaskFiles.cardinal yes size_ bank).congr (fun p => congrArg tally (slots_count p.val))

theorem ordinary (B : ℕ) :
    Prints src (fun p : Small B => Fields.natField (models p.val)) :=
  numbered (counted B)

end Paper7.OrdinaryMenuPublic.SmallCount
#print axioms Paper7.OrdinaryMenuPublic.SmallCount.ordinary
