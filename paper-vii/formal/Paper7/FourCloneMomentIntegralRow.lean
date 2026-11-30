import Paper7.FourCloneMomentRowMark

/-! The signed target child is an actual integer already before the
odd gap is cleared. All original column/row literals and zero-probe
partial shifts lie in the image of the ordinary integer ring. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open FinitePrecision NativeNetwork NativePackets NativeTiles SelectedRows ModeLabels
  PermissionUniversalSoft
open scoped BigOperators Classical
def Z:Subring ℚ:=(Int.castRingHom ℚ).range
theorem cast_mem (n:ℤ):(n:ℚ)∈Z:=⟨n,rfl⟩
theorem literal_mem (b:Bool):CNF.numeral (R:=ℚ) b∈Z:=by cases b <;>simp [CNF.numeral]
theorem gate_mem (a:ℕ) (i j:Bool):kernel (c a) i j∈Z:=by
  have h:c a∈Z:=cast_mem _
  cases i <;>cases j <;>simp only [kernel,Bool.false_eq_true,if_true,if_false] <;>
    first | exact Z.one_mem | exact Z.zero_mem | exact h | exact Z.sub_mem Z.one_mem h | simp
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B d r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r)
include live pr in
theorem integer (k:Fin B) (i:Fin (O.tiles.rows k g)):
    (∑x:ColBits O.tiles g,retainedCol F O g x*∑y:RowBits O.tiles g,retainedRow F O g y*rowTerm G reg σ F O s g k i y x)∈Z:=by
  apply Z.sum_mem;intro x _
  apply Z.mul_mem (Z.prod_mem (fun _ _=>literal_mem _))
  apply Z.sum_mem;intro y _
  apply Z.mul_mem (Z.prod_mem (fun _ _=>literal_mem _))
  rw [all_legs G reg σ F O s live pr]
  apply Z.prod_mem;intro p _;apply Z.prod_mem;intro j _
  unfold DerivativeVertex.marked;split
  · cases b:y p j <;>change _∈Z
    · exact Z.neg_mem Z.one_mem
    · exact Z.one_mem
  · exact gate_mem _ _ _
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.integer
