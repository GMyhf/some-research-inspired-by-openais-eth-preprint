import SharpFlowerSourceKernel
import GeneralSharpScale

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open SharpUpper.Canonical (Rows source unary)
open SharpETH (generalScale)

def bitBudget (n : ℕ) (rows : Rows) : ℕ := (source n rows).length+1

theorem bitBudget_declared (n : ℕ) (rows : Rows) : n+1≤bitBudget n rows := by
  simp only [bitBudget,source,unary,SharpUpper.Canonical.tally,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

/-- The DFS-only exponent is smaller than the manuscript general-density
scale on the comparison domain. -/
theorem walkScale_le_general {n : ℕ} (hn : 20≤n) :
    (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ))≤generalScale n := by
  let L:=Real.logb 2 (n:ℝ)
  have hN : (20:ℝ)≤n := by exact_mod_cast hn
  have a : (2:ℝ)≤L := by
    calc
      2 = Real.logb 2 4 := by
        rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have b : 1≤Real.logb 2 L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) a
  unfold generalScale
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) b) (Real.sqrt_nonneg _)

theorem generalScale_nonneg {n : ℕ} (hn : 20≤n) : 0≤generalScale n :=
  (div_nonneg (by positivity) (Real.sqrt_nonneg _)).trans (walkScale_le_general hn)

set_option maxHeartbeats 1800000 in
/-- The displayed outer budget from the measured canonical solver, at a
pure-quantitative boundary. The only exponential premise here is the
assumed live leaf clock: the source parser and buffers cost polynomials
in the actual canonical input bit length plus one. The space conclusion
does not depend on leaf running time or the number of leaves. -/
theorem outer_rate_of_live (k : ℕ) (P : ResourcePoly) (DT DW : ℕ→ℕ)
    (C : ℝ) (nonneg : 0≤C)
    (A d B e : ℕ)
    (liveT : ∀ n≥20, (DT n:ℝ)≤(A:ℝ)*((n:ℝ)+1)^d*(2:ℝ)^(C*generalScale n))
    (liveW : ∀ n≥20, DW n≤B*(n+1)^e) :
    ∃ F f G g : ℕ, ∀ n rows, 20≤n →
      let L:=bitBudget n rows
      ((P.eval L+walkCap k (bare (n,rows))*(P.eval L+28*DT n):ℕ):ℝ)≤
        (F:ℝ)*(L:ℝ)^f*(2:ℝ)^((C+1)*generalScale n) ∧
      P.eval L+28*DW n≤G*L^g := by
  obtain ⟨U,u,poly⟩:=P.polynomial
  let Cd:=4*(fuelConstant k+1)
  let z:=max u d
  let f:=2*k+1+z
  let F:=U+Cd*(U+28*A)
  let g:=max u e
  let G:=U+28*B
  refine ⟨F,f,G,g,?_⟩
  intro n rows h20
  let L:=bitBudget n rows
  let Z:=generalScale n
  have wn : n+1≤L := bitBudget_declared n rows
  have Lpos : 1≤L := by omega
  have Lreal : (0:ℝ)≤L := by positivity
  have zR : 0≤Z := generalScale_nonneg h20
  have q₁ : 1≤(2:ℝ)^(C*Z) := Real.one_le_rpow (by norm_num) (mul_nonneg nonneg zR)
  have q₂ : 1≤(2:ℝ)^((C+1)*Z) := Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) zR)
  have pitch := poly L Lpos
  have ztime : (P.eval L:ℝ)≤U*(L:ℝ)^z := by
    have h := Nat.mul_le_mul_left U (Nat.pow_le_pow_right Lpos (le_max_left u d))
    exact_mod_cast pitch.trans h
  have dtime : (DT n:ℝ)≤A*(L:ℝ)^z*(2:ℝ)^(C*Z) := by
    have scale := (Nat.pow_le_pow_left wn d).trans (Nat.pow_le_pow_right Lpos (le_max_right u d))
    have casted : ((n:ℝ)+1)^d≤(L:ℝ)^z := by exact_mod_cast scale
    exact (liveT n h20).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left casted (by positivity)) (by positivity))
  have coef : (P.eval L:ℝ)+28*DT n≤((U:ℝ)+28*A)*(L:ℝ)^z*(2:ℝ)^(C*Z) := by
    calc
      _ ≤ ((U:ℝ)*(L:ℝ)^z*(2:ℝ)^(C*Z))+28*((A:ℝ)*(L:ℝ)^z*(2:ℝ)^(C*Z)) :=
        add_le_add (ztime.trans (le_mul_of_one_le_right (by positivity) q₁))
          (mul_le_mul_of_nonneg_left dtime (by norm_num))
      _ = _ := by ring
  have count : (walkCap k (bare (n,rows)):ℝ)≤Cd*(L:ℝ)^(2*k+1)*(2:ℝ)^Z := by
    have h := sharp_walk_cap k (bare (n,rows)) (show 2≤n by omega)
    have p : ((n:ℝ)+1)^(2*k+1)≤(L:ℝ)^(2*k+1) := by
      exact_mod_cast Nat.pow_le_pow_left wn (2*k+1)
    have s : (2:ℝ)^((n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)))≤(2:ℝ)^Z :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (walkScale_le_general h20)
    refine h.trans ?_
    change 4*((fuelConstant k:ℝ)+1)*((n:ℝ)+1)^(2*k+1)*
      (2:ℝ)^((n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)))≤_
    have cEq : (Cd:ℝ)=4*((fuelConstant k:ℝ)+1) := by push_cast [Cd]; rfl
    rw [cEq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left p (by positivity)) s (by positivity) (by positivity)
  have pad : (P.eval L:ℝ)≤U*(L:ℝ)^f*(2:ℝ)^((C+1)*Z) := by
    have p : (L:ℝ)^z≤(L:ℝ)^f := by exact_mod_cast Nat.pow_le_pow_right Lpos (show z≤f by unfold f;omega)
    exact (ztime.trans (mul_le_mul_of_nonneg_left p (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) q₂)
  have joined : ((walkCap k (bare (n,rows))):ℝ)*((P.eval L:ℝ)+28*DT n)≤
      ((Cd:ℝ)*((U:ℝ)+28*A))*(L:ℝ)^f*(2:ℝ)^((C+1)*Z) := by
    calc
      _ ≤ (Cd*(L:ℝ)^(2*k+1)*(2:ℝ)^Z)*(((U:ℝ)+28*A)*(L:ℝ)^z*(2:ℝ)^(C*Z)) :=
        mul_le_mul count coef (by positivity) (by positivity)
      _ = _ := by
        calc
          _ = (Cd*((U:ℝ)+28*A))*((L:ℝ)^(2*k+1)*(L:ℝ)^z)*((2:ℝ)^Z*(2:ℝ)^(C*Z)) := by ring
          _ = _ := by rw [←pow_add,←Real.rpow_add (by norm_num : (0:ℝ)<2),
            show Z+C*Z=(C+1)*Z by ring]
  constructor
  · change ((P.eval L+walkCap k (bare (n,rows))*(P.eval L+28*DT n):ℕ):ℝ)≤
      (F:ℝ)*(L:ℝ)^f*(2:ℝ)^((C+1)*Z)
    push_cast
    calc
      _ ≤ _ := add_le_add pad joined
      _ = _ := by push_cast [F];ring
  · have pp := Nat.mul_le_mul_left U (Nat.pow_le_pow_right Lpos (le_max_left u e))
    have sp := Nat.mul_le_mul_left B ((Nat.pow_le_pow_left wn e).trans
      (Nat.pow_le_pow_right Lpos (le_max_right u e)))
    change P.eval L+28*DW n≤G*L^g
    calc
      _ ≤ U*L^g+28*(B*L^g) :=
        Nat.add_le_add (pitch.trans pp) (Nat.mul_le_mul_left _ ((liveW n h20).trans sp))
      _ = _ := by unfold G;ring

#print axioms bitBudget_declared
#print axioms walkScale_le_general
#print axioms outer_rate_of_live
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress


