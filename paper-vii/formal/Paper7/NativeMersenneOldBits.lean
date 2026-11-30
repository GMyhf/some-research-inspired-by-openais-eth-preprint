import Paper7.NativeMersenneOriginalGroups
import Paper7.FinitePrecisionSelectedRecurrence

/-! The original retained root tensor is literally a product of
one-port Boolean pins at the ends of a matching. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles NativeNetwork ModeLabels SelectedRows
open scoped BigOperators

def pin (R:Type*) [CommRing R] {T:Type*} [DecidableEq T] (x y:T):R:=if x=y then 1 else 0

theorem pi_pins (R:Type*) [CommRing R] {I:Type*} [Fintype I] {T:I→Type*} [∀i,DecidableEq (T i)]
    (x y:(i:I)→T i): (∏i,pin R (x i) (y i))=pin R x y:=by
  classical
  by_cases same:x=y
  · subst y;simp [pin]
  obtain ⟨i,diff⟩:=Function.ne_iff.mp same
  rw [pin,if_neg same];apply Finset.prod_eq_zero (Finset.mem_univ i);exact if_neg diff

def unaryRows (R:Type) [CommRing R] (a k:ℕ) (s:Symbols B groups) (g:Fin groups) (bits:RowBits ((fullSheet a B).tile s 0) g):R:=
  ∏p,∏i,pin R (bits p i) ((physicalPins a k s p g).1 i)

def unaryCols (R:Type) [CommRing R] (a k:ℕ) (s:Symbols B groups) (g:Fin groups) (bits:ColBits ((fullSheet a B).tile s 0) g):R:=
  ∏p,∏r,∏i,pin R (bits p r i) ((physicalPins a k s p g).2 ⟨r,i⟩)

theorem original_pins (R:Type) [CommRing R] (a k:ℕ) (s:Symbols B groups):
    inherited ((fullSheet a B).tile s 0) (unaryRows R a k s) (unaryCols R a k s)=pinnedMatch R a k s:=by
  classical
  funext g x
  have rows_:unaryRows R a k s g x.1=pin R x.1 (networkBits a k s g).1:=by
    unfold unaryRows;simp_rw [pi_pins];rfl
  have cols_:unaryCols R a k s g x.2=pin R x.2 (networkBits a k s g).2:=by
    unfold unaryCols;simp_rw [pi_pins];rfl
  rw [inherited,rows_,cols_]
  by_cases h:x.1=(networkBits a k s g).1 <;>by_cases j:x.2=(networkBits a k s g).2 <;>simp [pin,pinnedMatch,Prod.ext_iff,h,j]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.original_pins
