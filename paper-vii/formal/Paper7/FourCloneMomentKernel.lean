import Paper7.AlgebraPacketDeformation
import Paper7.FinitePrecisionNativeCrossing
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The public signed mesh coordinate L-1 is stored at the last element
of its 2L-word grid. The exact integer multiplier comes from the derivative
ratio of the two actual Lagrange denominators. -/
noncomputable section
namespace Paper7.FourCloneMoment.Kernel
open NativeCauchy NativePackets FinitePrecision Polynomial TruncatedProbeMenu
open scoped BigOperators Polynomial

def index {m:ℕ}:Fin (2^m)≃Word m where
  toFun i:=(i.val:Word m)
  invFun x:=⟨x.val,x.val_lt⟩
  left_inv i:=Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv x:=ZMod.natCast_zmod_val x

def line (k n:ℕ):ℤ:=∏j∈Finset.range n,if j=k then 1 else (k:ℤ)-j
theorem below (k:ℕ):line k k=(k.factorial:ℤ):=by
  rw [←Nat.descFactorial_self k,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl;intro j hj
  have h:=Finset.mem_range.mp hj
  rw [if_neg h.ne,Nat.cast_sub h.le]

theorem full (k h:ℕ):line k (k+h+1)=(-1:ℤ)^h*k.factorial*h.factorial:=by
  induction h with
  | zero=>
    simp only [Nat.add_zero,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,mul_one]
    unfold line
    rw [Finset.prod_range_succ,if_pos rfl,mul_one]
    exact below k
  | succ h ih=>
    have last: k+(h+1)=k+h+1:=by omega
    unfold line at ih ⊢
    rw [last,Finset.prod_range_succ,ih,if_neg (by omega),pow_succ,Nat.factorial_succ]
    push_cast;ring

theorem original_denominator {m:ℕ} (q:Word m):denominator q=line q.val (2^m):=by
  let f:=fun t:Word m=>if t=q then 1 else gap q t
  have drop : (∏t,f t)=denominator q:=by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
    have common : (∏t∈Finset.univ.erase q,f t)=denominator q:=
      Finset.prod_congr rfl (fun t ht=>if_neg (Finset.ne_of_mem_erase ht))
    rw [common]
    simp only [f,if_pos rfl,mul_one]
  rw [←drop,←index.prod_comp f]
  unfold line
  rw [←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl;intro i _
  have val_:(index i).val=i.val:=by simp only [index,Equiv.coe_fn_mk,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have same:index i=q ↔ i.val=q.val:=⟨fun h=>val_.symm.trans (congrArg ZMod.val h),fun h=>ZMod.val_injective _ (val_.trans h)⟩
  simp only [f,same,gap,val_]

def last (a:ℕ):Word (a+1):=((2^(a+1)-1:ℕ):Word (a+1))
theorem val_last (a:ℕ):(last a).val=2^(a+1)-1:=by
  rw [last,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))]
theorem val_center (a:ℕ):(origin a).val=2^a:=by
  rw [origin,ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [pow_succ];have pos:=Nat.two_pow_pos a;omega)]
def binomial (a:ℕ):ℤ:=-((2^(a+1)-1).choose (2^a):ℤ)

theorem denominator_ratio {a:ℕ} (active:0<a):
    denominator (last a)=binomial a*denominator (origin a):=by
  let L:=2^a
  have lp:0<L:=Nat.two_pow_pos _
  have period:2^(a+1)=L+L:=by rw [pow_succ];change L*2=L+L;omega
  have plain:line (L+L-1) (L+L)=(L+L-1).factorial:=by
    have eq_:(L+L-1)+0+1=L+L:=by omega
    simpa only [eq_,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,mul_one] using full (L+L-1) 0
  have middle:=full L (L-1)
  have odd_:Odd (L-1):=by
    obtain ⟨a',rfl⟩:=Nat.exists_eq_succ_of_ne_zero active.ne'
    refine ⟨2^a'-1,?_⟩
    change 2^(a'+1)-1=2*(2^a'-1)+1
    rw [pow_succ];have pos:=Nat.two_pow_pos a';omega
  rw [show L+(L-1)+1=L+L by omega,odd_.neg_one_pow] at middle
  have choose_:=Nat.choose_mul_factorial_mul_factorial (n:=L+L-1) (k:=L) (by omega)
  rw [show L+L-1-L=L-1 by omega] at choose_
  simp only [original_denominator,val_last,val_center,binomial,period,plain]
  change ((L+L-1).factorial:ℤ)= -((L+L-1).choose L:ℤ)*line L (L+L)
  rw [middle]
  exact_mod_cast (show ((L+L-1).factorial:ℤ) = -((L+L-1).choose L:ℤ)*((-1:ℤ)*L.factorial*(L-1).factorial) by
    nlinarith only [show (((L+L-1).choose L:ℤ)*L.factorial*(L-1).factorial)=((L+L-1).factorial:ℤ) by exact_mod_cast choose_])

theorem at_grid {m:ℕ} (o t d:Word m):
    probe ℚ o t d 0=if t=d then (denominator t:ℚ)/(denominator o:ℚ) else 0:=by
  rw [probe_eval,←original_at_chart,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,mul_zero,add_zero]
  simp only [original,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  have sub_ (q:Word m):(node o t:ℚ)-node o q=(gap t q:ℚ):=by simp [node,gap]
  simp_rw [sub_]
  by_cases h:t=d
  · subst d;rw [if_pos rfl,←Int.cast_prod];change _*(denominator t:ℚ)=_
    ring
  · rw [if_neg h,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ t⟩) (by simp [gap]),mul_zero]

theorem rational_zero {a B:ℕ} (G:Layout a B) (live:0<a) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)):
    weights G (last a) (0:ℚ) p i j=if (G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1 then (binomial a:ℚ) else 0:=by
  have pos:=Nat.two_pow_pos a
  have rel:=address_gap G i j
  unfold node gap at rel
  rw [val_center] at rel
  have same:last a=address G i j ↔ (G.rowSlot p i).val=0 ∧ (G.colSlot p j).val=2^a-1:=by
    have rr:=(G.rowSlot p i).isLt;have cc:=(G.colSlot p j).isLt
    constructor
    · intro eq_;rw [←eq_,val_last,pow_succ] at rel;omega
    · rintro ⟨hh,ff⟩;apply ZMod.val_injective _;rw [val_last];have eq_:=pow_succ (2:ℕ) a;omega
  change probe ℚ _ _ _ 0=_
  rw [at_grid,denominator_ratio live,Int.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast denominator_nonzero (origin a))]
  simp only [same]

end Paper7.FourCloneMoment.Kernel
#print axioms Paper7.FourCloneMoment.Kernel.denominator_ratio
#print axioms Paper7.FourCloneMoment.Kernel.rational_zero
