import Paper7.GlobalParityTowerWords

/-! Binary square-and-multiply, the last-coordinate pivot, and actual
binary dot-product queries on the deterministic tower. -/
namespace Paper7.GlobalParityTowerPower
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords
def unit:(i:ℕ)→Word i
  | 0=>fun _=>1
  | i+1=>join (unit i) 0
theorem unit_ (i:ℕ):unit i=(tower i).coords 1:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [coords];change join (unit i) 0=join ((tower i).coords 1) ((tower i).coords 0)
    rw [map_zero,ih]
def exponent :List Bool→ℕ
  | []=>0
  | b::bs=>(if b then 1 else 0)+2*exponent bs
def run (i:ℕ) (x:Word i):List Bool→Word i
  | []=>unit i
  | b::bs=>let q:=run i x bs;let s:=product i q q;if b then product i x s else s
theorem value (i:ℕ) (x:(tower i).K) (bs:List Bool):run i ((tower i).coords x) bs=(tower i).coords (x^exponent bs):=by
  induction bs with
  | nil=>rw [run,exponent,pow_zero,unit_]
  | cons b bs ih=>
    rw [run,ih,correct,exponent]
    cases b
    · simp only [Bool.false_eq_true,ite_false,zero_add,two_mul,pow_add]
    · simp only [ite_true,correct,two_mul,pow_add,pow_one]
def fee (i:ℕ) (bs:List Bool):ℕ:=bs.length*(2*steps i)
theorem bound (i:ℕ) (bs:List Bool):fee i bs≤2*bs.length*(width i)^3:=by
  simpa only [fee,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left (2*bs.length) (price i)
noncomputable def dual (i:ℕ) (b:Word i):(tower i).K→ₗ[F]F:=
  ∑j:Fin (width i),b j • ((LinearMap.proj j).comp (tower i).coords.toLinearMap)
theorem sum_ (b:Word i) (x:(tower i).K):dual i b x=∑j,b j*((tower i).coords x) j:=by
  simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe]
def dot {i:ℕ} (b x:Word i):F:=∑j,b j*x j
theorem filtered (i:ℕ) (b:Word i) (x:(tower i).K) (bs:List Bool):
    dot b (run i ((tower i).coords x) bs)=dual i b (x^exponent bs):=by rw [value,sum_];rfl
#print axioms value
#print axioms filtered
end Paper7.GlobalParityTowerPower
