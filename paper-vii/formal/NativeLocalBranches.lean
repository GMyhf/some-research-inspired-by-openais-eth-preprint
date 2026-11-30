import Paper7.OrdinaryMenuSpinPredicates

/-! Branch-local ordinary printers from the actual projected row words.
These consume projected bits and signs, not precomputed row values.
The raw descriptor splitter and width-correct scalar arithmetic are
separate obligations at the combined row dispatcher. -/
noncomputable section
namespace Paper7.DiagonalCompose.LocalBranches
open NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open OrdinaryMenuProbe.SpinPredicates OrdinaryMenuProbe.SlotSpins
open NativeDfsLeaf.MaskFile

variable {A : Type} {src : A→List Bool}

theorem orFlag {a b : A→Bool} (x : Flag src a) (y : Flag src b) :
    Flag src (fun i=>a i || b i) := by
  apply (choose x (constant src [true]) y).congr
  intro i
  cases hi : a i <;> simp [hi]

theorem equal_row (bits : A→List Bool) (word : Prints src bits) :
    Flag src (fun i=>decide ((∀q : Fin (bits i).length,spin (bits i) q.val=false) ∨
                            (∀q : Fin (bits i).length,spin (bits i) q.val=true))) := by
  have zero := every (fun i=>(bits i).length) bits word.length_ word false
  have one := every (fun i=>(bits i).length) bits word.length_ word true
  apply (orFlag zero one).congr
  intro i
  simp

theorem signed_row (n : A→Nat) (bits signs : A→List Bool)
    (width : Num src n) (actualBits : Prints src bits) (actualSigns : Prints src signs) :
    Flag src (fun i=>decide (∃q : Fin (n i),spin (bits i) q.val=spin (signs i) q.val)) := by
  let source := indexed src n
  have xs : Flag source (fun q : At n=>spin (bits q.1) q.2.val) :=
    at_bit ((copy source).first.then_ (actualBits.reindex Sigma.fst)) (copy source).second
  have ys : Flag source (fun q : At n=>spin (signs q.1) q.2.val) :=
    at_bit ((copy source).first.then_ (actualSigns.reindex Sigma.fst)) (copy source).second
  apply (some_ n (fun i q=>decide (spin (bits i) q.val=spin (signs i) q.val)) width (compare xs ys)).congr
  intro i
  simp

/-- Reads the complete ordered two-port word and chooses the indicated
existing full-width matrix entry. The four entries must be physically
constructed by their own arithmetic subroutine, not supplied for free. -/
theorem ordered_matrix (b c : A→Bool) (u00 u01 u10 u11 : A→List Bool)
    (bits : Prints src (fun i=>[b i,c i]))
    (f00 : Prints src u00) (f01 : Prints src u01)
    (f10 : Prints src u10) (f11 : Prints src u11) :
    Prints src (fun i=>if b i then (if c i then u11 i else u10 i)
                         else (if c i then u01 i else u00 i)) := by
  let tail := fun i=>[c i]
  have left : Flag src b := bits.then_ (takeBit b tail)
  have right : Flag src c := bits.then_ (dropOne b tail)
  exact choose left (choose right f11 f10) (choose right f01 f00)

#print axioms equal_row
#print axioms signed_row
#print axioms ordered_matrix
end Paper7.DiagonalCompose.LocalBranches
