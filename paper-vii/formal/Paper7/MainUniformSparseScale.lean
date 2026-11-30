import Paper7.MainUniformSparseLeafBatch
import Paper7.MainUniformFixedDensity

/-! Transfer the costs of the complete branch traversal and the
standardized common-size Hermite batch to the original input size. -/
noncomputable section
namespace Paper7.MainUniform.SparseJet
open SparseRaw MainSparse ScheduledLeaf Filter
open scoped Topology
def height (k:ℕ):ℕ:=20*(k+1)
def exponent (k n:ℕ):ℝ:=(n:ℝ)*rate k (Nat.clog 2 (Nat.clog 2 n)) (Nat.clog 2 n)
def factor (k:ℕ):ℕ:=160000*height k*(1+varConstant k)
theorem sizes (p:Original k):p.n≤N p ∧ N p≤height k*(leafOccurrence k p.t+1)*p.n:=by
  let b:=leafOccurrence k p.t
  have np:=p.positive;change 0<p.n at np
  have kn:k≤k*p.n:=Nat.le_mul_of_pos_right k np
  change p.n≤p.n+13*((b*p.n+1)*k)+3*(b*p.n+1)+4 ∧ p.n+13*((b*p.n+1)*k)+3*(b*p.n+1)+4≤20*(k+1)*(b+1)*p.n
  exact ⟨by omega,by nlinarith only [np,kn,Nat.zero_le (b*p.n),Nat.zero_le (k*b*p.n)]⟩
theorem eventual_size (k c:ℕ) (kp:0<k) : ∀ᶠ n:ℕ in atTop,
    c*(leafOccurrence k (outerParameter k n)+1)≤n := by
  let H := varConstant k
  filter_upwards [clog_atTop.eventually (clog_power_eventually 1 ((k+1)*2)),
    clog_atTop.eventually (eventually_ge_atTop 2),clog_power_eventually (c*H^2) 1] with n start size price
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  let t := outerParameter k n
  let B := leafOccurrence k t
  have vp : 0<ν := Nat.clog_pos (by decide) size
  have good : tradeoff k ν 0≤L := by simpa [tradeoff,ν,L,pow_mul] using start
  have cap := leaf_price k ν L kp vp good le_rfl
  have bp : B+1≤2^t*(B+1)*ν^2 := by
    have tw := Nat.one_le_pow t 2 (by decide)
    have v := Nat.one_le_pow 2 ν vp
    exact (by simpa using Nat.mul_le_mul_right (B+1) tw : B+1≤2^t*(B+1)).trans
      (by simpa using Nat.mul_le_mul_left (2^t*(B+1)) v)
  have square := Nat.le_self_pow (by decide : 2≠0) (2^t*(B+1)*ν^2)
  have lin : B+1≤H^2*L := bp.trans (square.trans cap)
  apply (Nat.mul_le_mul_left c lin).trans
  simpa only [Nat.pow_one,Nat.mul_assoc] using price

theorem factor_ge (k:ℕ):1≤80000*height k:=by unfold height;omega
theorem exp_nonneg (k n:ℕ):0≤exponent k n:=by dsimp [exponent,rate];positivity

theorem two_bills (k:ℕ) (kp:0<k):∀ᶠ n:ℕ in atTop,∀p:Original k,p.n=n→
    (p.power:ℝ)≤Real.exp (factor k*exponent k n) ∧
    (work (N p):ℝ)≤((2*n^4:ℕ):ℝ)*Real.exp (factor k*exponent k n):=by
  obtain ⟨s,workall⟩:=eventually_atTop.mp work_eventually
  filter_upwards [eventual_size k (height k) kp,clog_atTop.eventually (eventually_rate k kp),
    clog_atTop.eventually (eventually_ge_atTop 2),eventually_ge_atTop s] with n fits half log np
  intro p pn
  let t:=outerParameter k n;let L:=Nat.clog 2 n;let ν:=Nat.clog 2 L
  let B:=leafOccurrence k t;let H:=height k;let V:=varConstant k
  let σ:ℝ:=1/(2:ℝ)^t;let b:ℝ:=(B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L
  let z:=Real.exp (factor k*exponent k n)
  change σ+b≤2*(1+V:ℝ)*rate k ν L at half
  have span:=sizes p;rw [show p.t=t by simp [Original.t,t,pn],pn] at span
  change n≤N p ∧ N p≤H*(B+1)*n at span
  have sq:N p≤n^2:=span.2.trans (by rw [pow_two];exact Nat.mul_le_mul_right n fits)
  have price:=CnfSource.relative_rate n (N p) (H*(B+1)) log span.1 sq span.2
  have half_:=mul_le_mul_of_nonneg_left half (Nat.cast_nonneg n)
  have spos:0≤(n:ℝ)*σ:=by dsimp [σ];positivity
  have bpos:0≤(n:ℝ)*b:=by dsimp [b];positivity
  have factorShape:(factor k:ℝ)=160000*(H:ℝ)*(1+(V:ℝ)):=by simp only [factor,H,V,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have linear : (n:ℝ)*σ≤factor k*exponent k n ∧ 80000*(H:ℝ)*(n:ℝ)*b≤factor k*exponent k n:=by
    have cb:1≤80000*(H:ℝ):=by exact_mod_cast factor_ge k
    have larger:=mul_le_mul_of_nonneg_right cb spos
    have amp:=mul_le_mul_of_nonneg_left half_ (show 0≤80000*(H:ℝ) by positivity)
    have keep:=mul_nonneg (show 0≤80000*(H:ℝ) by positivity) bpos
    have keep':=mul_nonneg (show 0≤80000*(H:ℝ) by positivity) spos
    rw [factorShape];change _≤160000*(H:ℝ)*(1+V)*((n:ℝ)*rate k ν L) ∧ _≤160000*(H:ℝ)*(1+V)*((n:ℝ)*rate k ν L)
    constructor <;> nlinarith only [larger,amp,keep,keep']
  have idx:((n/2^t:ℕ):ℝ)≤(n:ℝ)*σ:=by
    dsimp only [σ];rw [mul_one_div,le_div_iff₀ (by positivity)];exact_mod_cast Nat.div_mul_le_self n (2^t)
  have power:(p.power:ℝ)≤z:=by
    change ((2^(p.n/2^(outerParameter k p.n)):ℕ):ℝ)≤_;rw [pn]
    apply (show ((2^(n/2^t):ℕ):ℝ)≤Real.exp (n/2^t:ℕ) by exact_mod_cast MainVisits.twoPow_exp (n/2^t)).trans
    exact Real.exp_le_exp.mpr (idx.trans linear.1)
  have rateN:20000*costRate (N p)≤80000*(H:ℝ)*(n:ℝ)*b:=by
    have paid:=mul_le_mul_of_nonneg_left price (by norm_num:(0:ℝ)≤20000)
    apply paid.trans_eq
    dsimp only [costRate,b,ν,L];push_cast;ring
  have expN:Real.exp (20000*(N p:ℝ)*(Nat.clog 2 (Nat.clog 2 (N p)):ℝ)^2/Real.sqrt (Nat.clog 2 (N p)))≤z:=by
    apply Real.exp_le_exp.mpr;apply le_trans _ (rateN.trans linear.2);apply le_of_eq;unfold costRate;ring
  have square:2*(N p:ℝ)^2≤((2*n^4:ℕ):ℝ):=by
    have eq:(n^2)^2=n^4:=by ring
    exact_mod_cast Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left sq 2).trans_eq eq)
  exact ⟨power,(workall _ (np.trans span.1)).trans (mul_le_mul square expN (Real.exp_pos _).le (by positivity))⟩
end Paper7.MainUniform.SparseJet
#print axioms Paper7.MainUniform.SparseJet.two_bills
