import Paper7.AlgebraNativePortGrid
import Paper7.AlgebraWordFactors

/-! The same full XOR and OR grids on the actual six-vertex source
restriction, retaining each independently chosen permission copy. -/

namespace Paper7.NativeSixGrid

open Finset CopyCuts WordRestriction PermissionFourDeterminant NativePortGrid
open scoped Classical BigOperators
noncomputable section

variable {N k K u m : ℕ} {A : Type} (s : Source N k K u A)

theorem assignment_local (cut : Port N K→Bool) (b : Bool)
    (v w : Fin k→Bool→Bool)
    (local_ : ∀i h,cut (pin s (i,h))=b → v i h=w i h)
    (p : Port N K) (side : cut p=b) : assignment s v p=assignment s w p := by
  by_cases marked : ∃i,p=pin s i
  · obtain ⟨⟨i,h⟩,rfl⟩:=marked
    rw [live_value,live_value]
    exact local_ i h side
  · exact frozen s v w p (fun i hi=>marked ⟨i,hi⟩)

def signs (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool)
    (j : Fin k) (b : Bool) : Bool :=
  if h : ∃i,ι i=j then if cut (pin s (j,b)) then !(y h.choose) else x h.choose else b

theorem signs_at (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool)
    (i : Fin m) (b : Bool) : signs s cut ι x y (ι i) b=
      if cut (pin s (ι i,b)) then !(y i) else x i := by
  have h : ∃j,ι j=ι i := ⟨i,rfl⟩
  have eq : h.choose=i := ι.injective h.choose_spec
  simp only [signs,dif_pos h,eq]

def grid (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool) : Port N K→Bool :=
  assignment s (signs s cut ι x y)

def half (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (b : Bool) (x : Fin m→Bool) : Side cut b :=
  fun p=>grid s cut ι x x p.val

theorem assembly (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool) :
    fill cut (half s cut ι false x) (half s cut ι true y)=grid s cut ι x y := by
  funext p
  unfold fill
  split
  next h=>
    apply assignment_local s cut true _ _ _ p h
    intro i b side
    simp only [signs,side,if_true]
  next h=>
    apply assignment_local s cut false _ _ _ p (Bool.eq_false_iff.mpr h)
    intro i b side
    simp only [signs,side,Bool.false_eq_true,if_false]

theorem count (root : Fin N) (large : 2≤N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k)
    (cross : ∀i,cut (pin s (ι i,false))≠cut (pin s (ι i,true))) (x y : Fin m→Bool) :
    countCNF root (grid s cut ι x y)=∏i,localNumber (x i) (y i) := by
  rw [grid,WordRestriction.count s root large]
  have kept (i : Fin m) :
      (signs s cut ι x y (ι i) false).toNat+(signs s cut ι x y (ι i) true).toNat=
      localNumber (x i) (y i) := by
    rw [signs_at,signs_at]
    have neq:=cross i
    cases a : cut (pin s (ι i,false)) <;> cases b : cut (pin s (ι i,true)) <;>
      simp_all [localNumber,Nat.add_comm]
  have outside (j : Fin k) (unused : j∉univ.map ι) :
      (signs s cut ι x y j false).toNat+(signs s cut ι x y j true).toNat=1 := by
    have no : ¬∃i,ι i=j := by simpa only [mem_map,mem_univ,true_and] using unused
    simp [signs,no]
  rw [←Finset.prod_subset (Finset.subset_univ (univ.map ι)) (fun j _ hj=>outside j hj),Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _=>kept i)

def matrix (root : Fin N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (decision : Bool) :
    Matrix (Fin m→Bool) (Fin m→Bool) ℤ :=
  fun x y=>(sample decision (countCNF root (grid s cut ι x y)) : ℕ)

theorem determinant (root : Fin N) (large : 2≤N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k)
    (cross : ∀i,cut (pin s (ι i,false))≠cut (pin s (ι i,true))) (decision : Bool) :
    (matrix s root cut ι decision).det=1 := by
  have equal : matrix s root cut ι decision=tensor (fun _ : Fin m=>localMatrix decision) := by
    ext x y
    simp only [matrix,count s root large cut ι cross,PermissionFourPhysical.positive,
      tensor,localMatrix,Nat.cast_prod]
  rw [equal]
  exact det_tensor _ (fun _=>local_det decision)

#print axioms assignment_local
#print axioms assembly
#print axioms count
#print axioms determinant

end
end Paper7.NativeSixGrid
