import NativeMatrixWord
import NativeScaleWord
import NativeSmallWords
import CollapsedNetwork

/-! Derive both complete coefficient words from the measured public
fields and the actual (if applicable) two ordered local spins. -/
noncomputable section
namespace Paper7.DiagonalCompose.CoefficientWords
open NativeDfsControl.Files NativeDfsLeaf.MaskFile
open WordClass.Physical
open DefinitionalCNF PermissionUniversalPathRead

theorem matrix_branch {A : Type} (src : A→List Bool) (p degree : A→Nat) (x y : A→Bool)
    (width : Num src p) (depth : Num src degree)
    (bits : Prints src (fun j=>[x j,y j])) :
    Prints src (fun j=>NativeBinary.encode (p j)
      (((PermissionUniversalPath.mat^(degree j)) (x j) (y j) : Int) : FinitePrecision.Word (p j))) := by
  let tail := fun j=>[y j]
  have x_ : Flag src x := bits.then_ (takeBit x tail)
  have y_ : Flag src y := bits.then_ (dropOne x tail)
  have unary {f : A→Bool} (one : Flag src f) : Num src (fun i=>(f i).toNat) := by
    apply (one.then_ (substitute _ (fun b=>if b then [true] else []))).congr
    intro i
    cases hf : f i <;> simp [hf, tally]
  apply MatrixWord.matrix_literals src p degree x y
  intro i
  fin_cases i
  · exact width
  · exact depth
  · exact unary x_
  · exact unary y_

theorem seed_word {A : Type} (src : A→List Bool) (p : A→Nat)
    (width : Num src p) (wide : ∀i,2≤p i) :
    Prints src (fun j=>NativeBinary.encode (p j) (1:FinitePrecision.Word (p j))) := by
  apply (LocalBranches.two_low_bits p (fun _=>true) (fun _=>false) width wide
    (constant src [true]) (constant src [false])).congr
  intro j
  have small : 1<2^p j := by have h:=wide j; exact (by decide : 1<2^2).trans_le (Nat.pow_le_pow_right (by decide) h)
  change BitStream.low (p j) 1 []=BitStream.low (p j) (1:FinitePrecision.Word (p j)).val []
  rw [show (1:FinitePrecision.Word (p j)).val=1 from by
    change (1:ZMod (2^p j)).val=1
    have hc : ((1:Nat):ZMod (2^p j)) = 1 := Nat.cast_one
    rw [← hc, ZMod.val_natCast,Nat.mod_eq_of_lt small]]

theorem isolated_branch {A : Type} (src : A→List Bool) (p k b e : A→Nat)
    (width : Num src p) (wide : ∀i,2≤p i)
    (twos : Num src k) (threes : Num src b) (fives : Num src e) :
    Prints src (fun j=>NativeBinary.encode (p j)
      ((((padding (b j) (e j) 0 : Nat):Int) * (2:Int)^(k j)) : FinitePrecision.Word (p j))) := by
  apply (ScaleWord.ordered_scale src p k b e width twos threes fives (seed_word src p width wide)).congr
  intro j
  apply congrArg (NativeBinary.encode (p j))
  simp only [padding,pow_zero,Nat.mul_one,Int.cast_mul,Int.cast_pow,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ofNat]
  ring

#print axioms matrix_branch
#print axioms seed_word
#print axioms isolated_branch
end Paper7.DiagonalCompose.CoefficientWords
