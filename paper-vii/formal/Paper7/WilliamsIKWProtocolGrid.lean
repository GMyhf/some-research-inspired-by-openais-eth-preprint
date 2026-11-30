import Paper7.WilliamsIKWProtocolObstruction

/-! Merlin sends the integer values at the fixed nodes 0 through D. One
common nonzero integer scales every interpolation polynomial, so verification
uses only addition, subtraction and multiplication, with no division,
rational input or test of divisibility. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Grid
open Finset
open _root_.Polynomial hiding degree
abbrev Node (d : ℕ) := Fin (d+1)
def point (j : Node d) : ℤ := j.val
def kernel (j : Node d) (z : ℤ) : ℤ := ∏i ∈ univ.erase j, (z-point i)
def denominator (j : Node d) := kernel j (point j)
def weight (j : Node d) : ℤ := ∏l ∈ univ.erase j, denominator l
def scale (d : ℕ) : ℤ := ∏l : Node d, denominator l
def interpolant (v : Node d → ℤ) : ZPoly :=
  ∑j, C (v j*weight j) * ∏i ∈ univ.erase j, (X-C (point i))
def value (v : Node d → ℤ) (z : ℤ) : ℤ := ∑j,v j*weight j*kernel j z

theorem scale_ne (d : ℕ) : scale d ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  unfold denominator kernel
  apply Finset.prod_ne_zero_iff.mpr
  intro i h
  apply sub_ne_zero.mpr
  intro eq_
  exact (Finset.mem_erase.mp h).1 (Fin.ext (Int.ofNat_inj.mp eq_).symm)

theorem evaluation (v : Node d → ℤ) (z : ℤ) : (interpolant v).eval z=value v z := by
  simp only [interpolant, value, kernel, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
theorem bounded (v : Node d → ℤ) : (interpolant v).natDegree≤d := by
  apply natDegree_sum_le_of_forall_le; intro j _
  apply (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans _)
  calc
    _ ≤ ∑_i ∈ univ.erase j, 1 := sum_le_sum (fun _ _ => natDegree_X_sub_C_le _)
    _ = _ := by simp

theorem node (v : Node d → ℤ) (j : Node d) : (interpolant v).eval (point j)=scale d*v j := by
  rw [evaluation, value, Finset.sum_eq_single j]
  · unfold scale weight denominator kernel
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    ring
  · intro i _ different
    have hit : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm different,mem_univ _⟩
    rw [show kernel i (point j)=0 from Finset.prod_eq_zero hit (sub_self _),mul_zero]
  · simp

theorem reconstructed (p : ZPoly) (h : p.natDegree≤d) :
    interpolant (fun j : Node d => p.eval (point j))=C (scale d)*p := by
  let v := fun j : Node d => p.eval (point j)
  by_contra different
  have few := limited (d+1) d (interpolant v) (C (scale d)*p) different (bounded _) ((natDegree_C_mul_le ..).trans h)
  have all_ : (univ.filter (fun j : Node d => (interpolant v).eval (j.val:ℤ)=(C (scale d)*p).eval (j.val:ℤ)))=univ := by
    ext j; simp only [mem_filter,mem_univ,true_and,iff_true]
    exact (node v j).trans (by rw [eval_mul,eval_C];rfl)
  rw [all_,Finset.card_univ,Fintype.card_fin] at few; omega
def scaled (d : ℕ) (e : Expr) := Expr.mul (.literal (scale d)) e
def readings (d : ℕ) (e : Expr) (k : ℕ) (pre : List ℤ) (j : Node d) := total e (pre++[point j]) k

theorem cube_mul {R : Type} [CommRing R] (a : R) (k : ℕ) (f : List Bool → R) :
    cube k (fun bs => a*f bs)=a*cube k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [cube, cube, mul_add, ih (fun bs => f (false::bs)), ih (fun bs => f (true::bs))]
theorem scaled_total (d : ℕ) (e : Expr) (pre : List ℤ) (k : ℕ) :
    total (scaled d e) pre k=scale d*total e pre k := cube_mul _ _ _
theorem scaled_line (d : ℕ) (e : Expr) (k : ℕ) (pre : List ℤ) :
    honest (scaled d e) k pre=C (scale d)*honest e k pre := by
  change cube k (fun bs => (scale d : ZPoly)*line e pre bs)=_
  rw [cube_mul, ←C_eq_intCast (R:=ℤ) (scale d)]; rfl
theorem readings_exact (d : ℕ) (e : Expr) (small : e.degree≤d) (k : ℕ) (pre : List ℤ) :
    interpolant (readings d e k pre)=honest (scaled d e) k pre := by
  have equal : readings d e k pre = fun j : Node d => (honest e k pre).eval (point j) :=
    funext (fun j => (honest_eval e k pre (point j)).symm)
  rw [equal, reconstructed _ ((honest_degree ..).trans small), scaled_line]

end Paper7.WilliamsIKW.SumCheck.Grid
#print axioms Paper7.WilliamsIKW.SumCheck.Grid.readings_exact
#print axioms Paper7.WilliamsIKW.SumCheck.Grid.scale_ne
