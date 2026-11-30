import Paper7.NativeMersenneBudgetTemplate
import Paper7.AlgebraPermissionSchedule
import Paper7.NativeDfsPublicRate

/-! The two original root schedules, including the ceiling logarithm
of the original Appendix D and the floor logarithm of the rescaled
degree ratio. The three-volume bound here follows from the chronological
graph collision theorem on the actual input incidences. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open NativePhysicalSlots.Packing NativeGraphLabels
open scoped BigOperators

def originalDegree (M:ℕ):ℕ:=⌈(M:ℝ)^(9/10:ℝ)⌉₊
theorem degree_power (M L:ℕ) (bound:M≤2^L):originalDegree M≤2^((9*L+9)/10):=by
  apply Nat.ceil_le.mpr
  have le_:(M:ℝ)≤(2:ℝ)^L:=by exact_mod_cast bound
  have degree:9*L≤10*((9*L+9)/10):=by omega
  have real_: (L:ℝ)*(9/10)≤((9*L+9)/10:ℕ):=by
    have n:(9:ℝ)*L≤10*(((9*L+9)/10:ℕ):ℝ):=by exact_mod_cast degree
    linarith
  calc (M:ℝ)^(9/10:ℝ)≤((2:ℝ)^L)^(9/10:ℝ):=Real.rpow_le_rpow (by positivity) le_ (by norm_num)
       _=(2:ℝ)^((L:ℝ)*(9/10)) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
       _≤(2:ℝ)^(((9*L+9)/10:ℕ):ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) real_
       _=_:=by rw [Real.rpow_natCast];norm_cast

theorem canonical_volume (x:Fin M→Fin V) (y:Fin M→Fin H) (large:4≤PermissionSchedule.appendixDepth M)
    (dl:∀v,Fintype.card {e//x e=v}≤originalDegree M) (dr:∀v,Fintype.card {e//y e=v}≤originalDegree M):
    let u:=PermissionSchedule.appendixDepth M
    packets (graphTag x y (2*u))*side u≤3*M:=by
  let u:=PermissionSchedule.appendixDepth M;let a:=2*u;let L:=Nat.clog 2 M;let D:=originalDegree M
  have us:u=L/131072:=rfl
  have ls:4*131072≤L:=by change 4≤L/131072 at large;omega
  have mp:1<M:=by
    by_contra! low
    have h:=Nat.clog_mono_right 2 low
    change L≤Nat.clog 2 1 at h;rw [Nat.clog_one_right] at h;omega
  have grid:2^(L-1)≤M:=(Nat.pow_pred_clog_lt_self (b:=2) (by decide) mp).le
  have d:D≤2^((9*L+9)/10):=degree_power M L (Nat.le_pow_clog (by decide) M)
  have num:classes a=2^(12*a):=by
    change (2^6:ℕ)^a*(2^6)^a=_;rw [←pow_mul,←pow_add];congr 1;omega
  have two:2*(classes a)^2*D≤M:=by
    apply (Nat.mul_le_mul_left (2*(classes a)^2) d).trans
    rw [num,←pow_mul,←pow_succ',←pow_add]
    apply (Nat.pow_le_pow_right (by decide:0<2) _).trans grid
    dsimp only [a];omega
  have ax:2^a*classes a≤M:=by rw [num,←pow_add];apply (Nat.pow_le_pow_right (by decide:0<2) _).trans grid;dsimp only [a];omega
  exact volume _ D (original_collision x y _ dl dr) two ax

def bounds (tag:Fin M→Class (2*u)) (pos:0<u) (p c:ℕ):Prop:=
  let X:=RootMenu tag pos p
  24*M*side u≤width M u p*u ∧ width M u p*u≤(c+40)*M*side u ∧
    (2:ℝ)^((M:ℝ)/(64*Real.sqrt u))≤Fintype.card X ∧
    (Fintype.card X:ℝ)≤Real.exp (((4*c+172:ℕ):ℝ)*M/Real.sqrt u)

theorem finite (M u p c:ℕ) (tag:Fin M→Class (2*u)) (large:4≤u) (mp:0<M)
    (cap:packets tag*side u≤3*M) (start:p≤c*M):bounds tag (by omega) p c:=by
  obtain ⟨lo,hi,lower,upper⟩:=template M u p c tag large mp cap start
  have A:(0:ℝ)<radius u:=by exact_mod_cast (Nat.zero_lt_succ u.sqrt)
  have B:(0:ℝ)<Real.sqrt u:=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<u by omega))
  have sq:=square u large
  have r1:(u:ℝ)≤(radius u:ℝ)^2:=by exact_mod_cast sq.1
  have r2:(radius u:ℝ)^2≤4*(u:ℝ):=by exact_mod_cast sq.2.1
  have root:=Real.sq_sqrt (Nat.cast_nonneg u)
  have left_:Real.sqrt u≤radius u:=by nlinarith only [r1,root,A,B]
  have right_:(radius u:ℝ)≤2*Real.sqrt u:=by nlinarith only [r2,root,A,B]
  refine ⟨lo,hi,(Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
      (by positivity:0<32*(radius u:ℝ)) (by linarith:32*(radius u:ℝ)≤64*Real.sqrt u))).trans lower,?_⟩
  exact upper.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) B left_))

theorem canonical (x:Fin M→Fin V) (y:Fin M→Fin H) (p c:ℕ) (large:4≤PermissionSchedule.appendixDepth M)
    (dl:∀v,Fintype.card {e//x e=v}≤originalDegree M) (dr:∀v,Fintype.card {e//y e=v}≤originalDegree M)
    (start:p≤c*M):
    bounds (graphTag x y (2*PermissionSchedule.appendixDepth M)) (by omega) p c:=by
  have mp:0<M:=by
    by_contra! h
    have z:M=0:=by omega
    rw [z] at large
    simp [PermissionSchedule.appendixDepth] at large
  exact finite _ _ _ _ _ large mp (canonical_volume x y large dl dr) start

def ratio (M δ:ℕ):ℕ:=(M/δ).log2/131072

theorem ratio_active (M δ:ℕ) (large:4≤ratio M δ):NativePrinted.leafThreshold M (M/δ).log2<M:=by
  let L:=(M/δ).log2
  have le_:4*131072≤L:=by change 4≤L/131072 at large;omega
  have root:2≤L.sqrt:=Nat.le_sqrt.mpr (by omega)
  have rm:L≤M:=(Nat.log2_le_self ..).trans (Nat.div_le_self ..)
  change M ⌈/⌉ L.sqrt<M
  apply lt_of_le_of_lt _ (show M-1<M by omega)
  apply (ceilDiv_le_iff_le_mul (by omega:0<L.sqrt)).mpr
  have r:=Nat.mul_le_mul_right (M-1) root;omega

theorem rescaled (x:Fin M→Fin V) (y:Fin M→Fin H) (δ p c:ℕ) (dp:0<δ) (large:4≤ratio M δ)
    (dl:∀v,Fintype.card {e//x e=v}≤δ) (dr:∀v,Fintype.card {e//y e=v}≤δ)
    (start:p≤c*M):bounds (graphTag x y (2*ratio M δ)) (by omega) p c:=by
  let L:=(M/δ).log2
  have high:6≤L:=by change 4≤L/131072 at large;omega
  have act:=ratio_active M δ large
  have h:=packed x y M δ 0 dp high act (fun v=>(dl v).trans (le_max_left ..)) (fun v=>(dr v).trans (le_max_left ..))
  have printed:=h.2.1
  rw [(NativeDfsSchedule.first L).2] at printed
  exact finite _ _ _ _ _ large (Nat.zero_le _ |>.trans_lt act) printed start

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.canonical
#print axioms Paper7.NativeMersenne.Budget.rescaled
