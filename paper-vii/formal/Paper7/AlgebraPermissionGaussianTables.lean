import Paper7.AlgebraPermissionGaussianSwapTable
import Paper7.AlgebraPermissionGaussianPreserve

/-! Both rectangle writers protect the whole earlier register bank on
every input. A finite source table and the exact row transposition are
related to their actual natural-number RAM offsets. -/
namespace Paper7.PermissionGaussianTables
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianRectangle PermissionGaussianPreserve PermissionGaussianMinors

def ints {n:ℕ} (A:ZSquare n) (i j:ℕ):ℤ:=
  if hi:i<n then if hj:j<n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
theorem at_ (A:ZSquare n) (i j:Fin n):ints A i j=A i j:=by simp [ints,i.isLt,j.isLt]
abbrev Holds (w a:ℕ) (m:ℤ→Bool) (A:ZSquare n):Prop:=
  ∀i j:Fin n,view m (addr w a n i j) w=encode w (A i j:Word w)
theorem read (w a:ℕ) (m:ℤ→Bool) (A:ZSquare n):
    Holds w a m A ↔ holds w a n n m (fun i j=>(ints A i j:Word w)):=by
  constructor
  · intro h i j hi hj;simpa only [ints,dif_pos hi,dif_pos hj] using h ⟨i,hi⟩ ⟨j,hj⟩
  · intro h i j;simpa only [at_] using h i.val j.val i.isLt j.isLt

theorem move (w:ℕ) (A:ZSquare (n+1)) (r i j:Fin (n+1)):
    PermissionGaussianSwapTable.moved (fun i j=>(ints A i j:Word w)) r i j=
      ((PermissionGaussianRun.moved A r i j:ℤ):Word w):=by
  unfold PermissionGaussianSwapTable.moved PermissionGaussianRun.moved Matrix.submatrix
  by_cases z:i=0
  · subst i;simp [at_]
  · by_cases eq:i=r
    · subst i
      have h:r.val≠0:=fun v=>z (Fin.ext v)
      simp [h,show ints A 0 j=A 0 j from at_ A 0 j]
    · have h:i.val≠0:=fun v=>z (Fin.ext v)
      have nr:i.val≠r.val:=fun v=>eq (Fin.ext v)
      simp [h,nr,Equiv.swap_apply_of_ne_of_ne z eq,at_]

theorem swap_before (w n a flags d:ℕ):Keeps d (PermissionGaussianSwapTable.code_ w n a flags d):=by
  apply loop;intro i hi;apply loop;intro j hj
  have place:=bounded (List.mem_range.mp hi) (List.mem_range.mp hj) w d
  have lower:d≤addr w d (n+1) i j:=Nat.le_add_right .. 
  have temp:addr w d (n+1) i j≤PermissionGaussianSwapTable.scratch w n d:=(Nat.le_add_right _ w).trans place
  apply smaller _ lower
  unfold PermissionGaussianSwapTable.cell
  split
  · exact PermissionGaussianPreserve.first _ _ _ _ _ _ temp 
  · exact PermissionGaussianPreserve.tail _ _ _ _ _ _ temp 

theorem schur_before (k n a previous d:ℕ) (fit:a+(k+1)*((n+1)*(n+1))≤d):
    Keeps d (PermissionGaussianSchurTable.code_ k n a previous d):=by
  apply loop;intro i hi;apply loop;intro j hj
  have ir:=List.mem_range.mp hi;have jc:=List.mem_range.mp hj
  let w:=k+1
  let s:=PermissionGaussianSchurTable.end_ k d n
  have ds:d≤s:=Nat.le_add_right .. 
  have loc (r c:ℕ) (hr:r<n+1) (hc:c<n+1):addr w a (n+1) r c+w≤s:=((bounded hr hc w a).trans fit).trans ds
  have end_:addr w d n i j≤s:=(Nat.le_add_right _ w).trans (bounded ir jc w d)
  apply smaller _ (show d≤addr w d n i j from Nat.le_add_right ..)
  exact PermissionGaussianPreserve.cell k _ _ _ _ previous _ s (loc 0 0 (by omega) (by omega))
    (loc (i+1) (j+1) (by omega) (by omega)) (loc (i+1) 0 (by omega) (by omega)) (loc 0 (j+1) (by omega) (by omega)) end_

#print axioms move
#print axioms swap_before
#print axioms schur_before
end Paper7.PermissionGaussianTables
