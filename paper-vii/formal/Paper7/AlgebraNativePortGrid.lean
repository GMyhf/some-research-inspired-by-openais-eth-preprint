import Paper7.AlgebraSwitchDigitCNF
import Paper7.AlgebraPermissionFourPhysical

/-! Full two-sided grids on the original physical permission ports.
Every arc may use its own permission copy. Only the selected crossed
pairs remain variable; other switches retain the fixed signs (0,1). -/

namespace Paper7.NativePortGrid

open Finset HCSwitch CopyCuts SwitchDigitCNF PermissionFourDeterminant
open scoped Classical BigOperators
noncomputable section

variable {N k K m : ℕ} (large : 2≤N) (fit : 4*k≤N)
  (σ : Equiv.Perm (Fin N)) (pick : Fin k→Bool→Fin 3) (rep : Edge N→Fin K)

abbrev Side (cut : Port N K→Bool) (b : Bool) := {p : Port N K // cut p=b}→Bool

def fill (cut : Port N K→Bool) (x : Side cut false) (y : Side cut true) (p : Port N K) : Bool :=
  if h : cut p=true then y ⟨p,h⟩ else x ⟨p,Bool.eq_false_iff.mpr h⟩

theorem setting_local (cut : Port N K→Bool) (b : Bool)
    (s t : Fin k→Bool→Bool)
    (local_ : ∀i h,cut (pin large fit σ pick rep i h)=b → s i h=t i h)
    (p : Port N K) (side : cut p=b) :
    setting fit σ pick rep s p=setting fit σ pick rep t p := by
  unfold setting
  split
  next copy=>
    apply decide_eq_decide.mpr
    apply and_congr_right
    intro _
    apply forall_congr';intro i
    apply forall_congr';intro h
    apply imp_congr_right
    intro atEdge
    have he : p.1=marked large fit σ pick i h := Subtype.ext atEdge
    have pe : p=pin large fit σ pick rep i h :=
      Prod.ext he (copy.trans (congrArg rep he))
    rw [local_ i h (by rw [←pe];exact side)]
  next=>rfl

def signs (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool)
    (j : Fin k) (b : Bool) : Bool :=
  if h : ∃i,ι i=j then
    if cut (pin large fit σ pick rep j b) then !(y h.choose) else x h.choose
  else b

theorem signs_at (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool)
    (i : Fin m) (b : Bool) :
    signs large fit σ pick rep cut ι x y (ι i) b=
      if cut (pin large fit σ pick rep (ι i) b) then !(y i) else x i := by
  have h : ∃j,ι j=ι i := ⟨i,rfl⟩
  have eq : h.choose=i := ι.injective h.choose_spec
  simp only [signs,dif_pos h,eq]

def grid (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool) : Port N K→Bool :=
  setting fit σ pick rep (signs large fit σ pick rep cut ι x y)

def half (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (b : Bool) (x : Fin m→Bool) : Side cut b :=
  fun p=>grid large fit σ pick rep cut ι x x p.val

theorem assembly (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (x y : Fin m→Bool) :
    fill cut (half large fit σ pick rep cut ι false x) (half large fit σ pick rep cut ι true y)=
      grid large fit σ pick rep cut ι x y := by
  funext p
  unfold fill
  split
  next h=>
    apply setting_local large fit σ pick rep cut true _ _ _ p h
    intro i b side
    simp only [signs,side,if_true]
  next h=>
    have side : cut p=false := Bool.eq_false_iff.mpr h
    apply setting_local large fit σ pick rep cut false _ _ _ p side
    intro i b own
    simp only [signs,own,Bool.false_eq_true,if_false]

def localNumber (x y : Bool) : ℕ := x.toNat+(!y).toNat

theorem count (root : Fin N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k)
    (cross : ∀i,cut (pin large fit σ pick rep (ι i) false)≠cut (pin large fit σ pick rep (ι i) true))
    (x y : Fin m→Bool) :
    countCNF root (grid large fit σ pick rep cut ι x y)=∏i,localNumber (x i) (y i) := by
  rw [grid,physical_paths large fit σ pick rep root]
  change (∏j,((signs large fit σ pick rep cut ι x y j false).toNat+
    (signs large fit σ pick rep cut ι x y j true).toNat))=_
  have kept (i : Fin m) :
      (signs large fit σ pick rep cut ι x y (ι i) false).toNat+
      (signs large fit σ pick rep cut ι x y (ι i) true).toNat=localNumber (x i) (y i) := by
    rw [signs_at,signs_at]
    have neq:=cross i
    cases a : cut (pin large fit σ pick rep (ι i) false) <;>
      cases b : cut (pin large fit σ pick rep (ι i) true) <;>
      simp_all [localNumber,Nat.add_comm]
  have outside (j : Fin k) (unused : j∉univ.map ι) :
      (signs large fit σ pick rep cut ι x y j false).toNat+
      (signs large fit σ pick rep cut ι x y j true).toNat=1 := by
    have no : ¬∃i,ι i=j := by simpa only [mem_map,mem_univ,true_and] using unused
    simp [signs,no]
  rw [←Finset.prod_subset (Finset.subset_univ (univ.map ι)) (fun j _ hj=>outside j hj),Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _=>kept i)

def localMatrix (decision : Bool) : Matrix Bool Bool ℤ :=
  fun x y=>(sample decision (localNumber x y) : ℕ)

theorem local_det (decision : Bool) : (localMatrix decision).det=1 := by
  rw [det_bool]
  cases decision <;> norm_num [localMatrix,localNumber,sample]

def matrix (root : Fin N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k) (decision : Bool) :
    Matrix (Fin m→Bool) (Fin m→Bool) ℤ :=
  fun x y=>(sample decision (countCNF root (grid large fit σ pick rep cut ι x y)) : ℕ)

theorem determinant (root : Fin N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k)
    (cross : ∀i,cut (pin large fit σ pick rep (ι i) false)≠cut (pin large fit σ pick rep (ι i) true))
    (decision : Bool) : (matrix large fit σ pick rep root cut ι decision).det=1 := by
  have equal : matrix large fit σ pick rep root cut ι decision=
      tensor (fun _ : Fin m=>localMatrix decision) := by
    ext x y
    simp only [matrix,count large fit σ pick rep root cut ι cross,
      PermissionFourPhysical.positive,tensor,localMatrix,Nat.cast_prod]
  rw [equal]
  exact det_tensor _ (fun _=>local_det decision)

#print axioms setting_local
#print axioms assembly
#print axioms count
#print axioms determinant

end
end Paper7.NativePortGrid
