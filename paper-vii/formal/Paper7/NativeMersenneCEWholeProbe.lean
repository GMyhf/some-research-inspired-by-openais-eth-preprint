import Paper7.NativeMersenneCEPinWriter

/-! On this matching the old tensors fix both independent spins.
At any printed kernel the full probe is therefore one ordinary row
product. The same concrete kernel and pin records were used above. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativePackets NativePhysicalSlots NativePhysicalSlots.Packing FinitePrecision
open scoped BigOperators

theorem pinned_deformation (R:Type) [CommRing R] (G:Layout a B) (Y₀:Y G) (X₀:Xbits G) (W:MatrixEntry G R):
    deformation G (fun y=>∏p,∏i,pin R (y p i) (Y₀ p i)) (fun x=>∏p,∏i,pin R (x p i) (X₀ p i)) W=
      ∏p,∏i,if Y₀ p i then form G W p (X₀ p) i else 1-form G W p (X₀ p) i:=by
  classical
  have r (y:Y G):(∏p,∏i,pin R (y p i) (Y₀ p i))=pin R y Y₀:=by simp_rw [pi_pins]
  have c (x:Xbits G):(∏p,∏i,pin R (x p i) (X₀ p i))=pin R x X₀:=by simp_rw [pi_pins]
  unfold deformation;simp only [r,c]
  rw [Finset.sum_eq_single X₀,Finset.sum_eq_single Y₀]
  · simp [pin]
  · intro y _ neq;simp [pin,neq]
  · simp
  · intro x _ neq;simp [pin,neq]
  · simp

def matchLayout (s:ℕ):= (fromEdges (placement (chosenTag s))).layout
def fullRows (s:ℕ):Y (matchLayout s):=fun p i=>rowSpin s ((positions s).symm (p,(matchLayout s).rowSlot p i))
def fullCols (s:ℕ):Xbits (matchLayout s):=fun p j=>colSpin s ((positions s).symm (p,(matchLayout s).colSlot p j))

theorem whole_probe (s p:ℕ):
    let G:=matchLayout s;let R:=Word (Scale.width s p);let Y₀:=fullRows s;let X₀:=fullCols s
    let W:=weights G (rootPoint (Scale.a s)) (1:R)
    deformation G (fun y=>∏P,∏i,pin R (y P i) (Y₀ P i)) (fun x=>∏P,∏j,pin R (x P j) (X₀ P j)) W=
      ∏P,∏i,if Y₀ P i then form G W P (X₀ P) i else 1-form G W P (X₀ P) i:=pinned_deformation .. 

theorem root_count (Y₀ X₀:Fin M→Bool):
    (∑b:Fin M→Bool,(∏e,pin ℤ (b e) (Y₀ e))*(∏e,pin ℤ (b e) (X₀ e)))=if Y₀=X₀ then 1 else 0:=by
  classical
  simp only [pi_pins]
  rw [Finset.sum_eq_single Y₀]
  · simp [pin]
  · intro b _ neq;simp [pin,neq]
  · simp

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.whole_probe
#print axioms Paper7.NativeMersenne.GraphFirst.root_count
