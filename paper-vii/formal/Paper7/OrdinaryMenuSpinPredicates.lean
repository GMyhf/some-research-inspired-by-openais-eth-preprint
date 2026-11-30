import Paper7.OrdinaryMenuSlotSpins
import Paper7.GlobalParityLengthAdvice
import Paper7.NativeDfsLeafMaskFile
import Paper7.WordClassPhysicalLists

/-! Byte programs test only the occupied positions supplied by a
vertex. Their number is public. The input spin word is zero-extended
at its end by the usual source reader. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe.SpinPredicates
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
attribute [local irreducible] Prints Computes
variable {X : Type} {S : X→Files.Word}

theorem invert {f : X→Bool} (a : Flag S f) : Flag S (fun x=>!(f x)) := by
  apply (a.then_ (substitute _ (fun b=>[!b]))).congr
  intro x
  rfl
theorem compare {f g : X→Bool} (a : Flag S f) (b : Flag S g) : Flag S (fun x=>decide (f x=g x)) := by
  apply (NativeDfsLeaf.MaskFile.choose a b (invert b)).congr
  intro x
  change (if f x then [g x] else [!(g x)])=[decide (f x=g x)]
  cases f x <;>cases g x <;>rfl
theorem some_ (n : X→ℕ) (test : (x:X)→Fin (n x)→Bool) (w : Num S n)
    (bit : Flag (indexed S n) (fun j:At n=>test j.1 j.2)) : Flag S (fun x=>decide (∃j,test x j=true)) :=
  (vector S n test w bit).then_ (GlobalParityAdvice.any_file n test)
theorem every (n : X→ℕ) (xs : X→Files.Word) (w : Num S n) (bytes : Prints S xs) (b : Bool) :
    Flag S (fun x=>decide (∀j:Fin (n x),SlotSpins.spin (xs x) j.val=b)) := by
  let F:=indexed S n
  let test:=fun (x:X) (j:Fin (n x))=>decide (SlotSpins.spin (xs x) j.val=b)
  have at_ : Flag F (fun j:At n=>SlotSpins.spin (xs j.1) j.2.val) :=
    at_bit ((copy F).first.then_ (bytes.reindex Sigma.fst)) (copy F).second
  have yes : Flag F (fun j:At n=>test j.1 j.2) := compare at_ (constant F [b])
  apply (invert (some_ n (fun x j=>!(test x j)) w (invert yes))).congr
  intro x
  apply congrArg (fun z:Bool=>[z])
  apply Bool.eq_iff_iff.mpr
  simp [test]

end Paper7.OrdinaryMenuProbe.SpinPredicates
#print axioms Paper7.OrdinaryMenuProbe.SpinPredicates.every
