import Paper7.NativeDfsFileSplit

/-! Read an actual coefficient prefix and prepend one physical zero per
unused variable. The canonical high-zero trimming pass is separate. -/
namespace SharpETH.Ordinary
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeBinary

theorem coefficient_prefix {α : Type} (src : α → Word) (w : α → ℕ)
    (coeff rest : α → Word) (len : ∀ i, (coeff i).length = w i)
    (width : Prints src (fun i => tally (w i)))
    (payload : Prints src (fun i => coeff i ++ rest i)) :
    Prints src coeff := by
  exact ((width.both payload).then_
    (splitAt_ coeff rest (fun i => tally (w i)) (by simp [tally, len]))).first

theorem unused_shift_file {α : Type} (src : α → Word) (u : α → ℕ)
    (coeff : α → Word) (unused : Prints src (fun i => tally (u i)))
    (payload : Prints src coeff) :
    Prints src (fun i => List.replicate (u i) false ++ coeff i) := by
  have zeros : Prints src (fun i => List.replicate (u i) false) := by
    apply (unused.then_ (substitute _ (fun _ => [false]))).congr
    intro i
    rw [← List.map_eq_flatMap,List.map_const']
    simp [tally]
  exact zeros.append payload

#print axioms coefficient_prefix
#print axioms unused_shift_file
end SharpETH.Ordinary
