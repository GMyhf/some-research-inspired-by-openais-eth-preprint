import Paper7.NativeBooleanStandardVerifier
import Paper7.ReductionCountingModel

/-! Exact standard #P multiplicity for original arithmetic files.
There are no auxiliary machine, parser, or tableau witness choices. -/
namespace Paper7.NativeBoolean.StandardCount
open ReductionLanguages NativeArithmeticFile BinaryCode Evaluation

def assignmentEquiv (V : Verifier) (n : ℕ) (ops : List Op)
    (checked : ∀y : Fin (7*(oneBit n ops).write.length+1)→Bool,
      Accepts V.decider (pair (query (oneBit n ops)) y) ↔
        tailZero n y ∧ valueOne n ops (restricted (witness_fits (oneBit n ops)) y)=1) :
    {x : Fin n→Bool // valueOne n ops x=1} ≃
      {y : Fin (7*(oneBit n ops).write.length+1)→Bool // Accepts V.decider (pair (query (oneBit n ops)) y)} where
  toFun x:=⟨padded n _ x.val,(checked _).mpr ⟨padded_tail (witness_fits (oneBit n ops)) x.val,
    by rw [restricted_padded];exact x.property⟩⟩
  invFun y:=⟨restricted (witness_fits (oneBit n ops)) y.val,((checked _).mp y.property).2⟩
  left_inv x:=Subtype.ext (restricted_padded (witness_fits (oneBit n ops)) x.val)
  right_inv y:=Subtype.ext (padded_restricted (witness_fits (oneBit n ops)) y.val ((checked _).mp y.property).1)

theorem count_width (V : Verifier) (x : Input) (W : ℕ) (width : W=x.1+1) :
    paths V 1 1 x=Nat.card {y : Fin W→Bool // Accepts V.decider (pair x y)}:=by
  subst W
  unfold ReductionLanguages.paths
  have size_ : 1*(x.1+1)^1=x.1+1:=by simp
  rw [size_]

theorem counted : ∃V : Verifier,∀n ops,Valid (base n) ops →
    paths V 1 1 (query (oneBit n ops))=Nat.card {x : Fin n→Bool // valueOne n ops x=1}:=by
  obtain ⟨V,checked⟩:=verifier
  refine ⟨V,?_⟩
  intro n ops legal
  rw [count_width V (query (oneBit n ops)) (7*(oneBit n ops).write.length+1) (by
    change 7*(oneBit n ops).write.length+1=(oneBit n ops).write.length*7+1
    omega)]
  exact Nat.card_congr (assignmentEquiv V n ops (checked n ops legal)).symm

theorem sharp_original : ∃f : Input→ℕ,SharpP f ∧ ∀D : Description,D.precision=1 → Valid (base D.inputs) D.body →
    f (query D)=Nat.card {x : Fin D.inputs→Bool // valueOne D.inputs D.body x=1}:=by
  obtain ⟨V,works⟩:=counted
  refine ⟨paths V 1 1,paths_sharp V 1 1,?_⟩
  intro D precision legal
  cases D with
  | mk n p ops=>
    change p=1 at precision
    subst p
    exact works n ops legal

#print axioms counted
#print axioms sharp_original
end Paper7.NativeBoolean.StandardCount
