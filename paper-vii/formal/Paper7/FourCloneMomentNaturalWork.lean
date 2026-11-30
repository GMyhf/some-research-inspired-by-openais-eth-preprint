import Paper7.FourCloneMomentArithmetic
import Paper7.NormalBarrierSparseWalshCIBitRows

/-! Paid positive-integer arithmetic for the joint first-coefficient
evaluator. Exponentiation here is repeated multiplication and the
division instruction is genuine binary long division. -/
noncomputable section
namespace Paper7.FourCloneMoment.NaturalWork
open DenseIndexed
open scoped Classical BigOperators
def constant (v:ℕ):Paid ℕ:=⟨v,1⟩
def map2 (f:ℕ→ℕ→ℕ) (x y:Paid ℕ):Paid ℕ:=⟨f x.val y.val,x.ops+y.ops+1⟩
def power (v n:ℕ):Paid ℕ:=Nat.rec (constant 1) (fun _ z=>map2 (·*·) z (constant v)) n
theorem power_exact (v n:ℕ):(power v n).val=v^n ∧ (power v n).ops=2*n+1:=by
  induction n with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>
    constructor
    · change (power v n).val*v=v^(n+1);rw [ih.1,pow_succ]
    · change (power v n).ops+1+1=2*(n+1)+1;omega
def fold {I:Type} (m:Bool) (f:I→Paid ℕ):List I→Paid ℕ
  | []=>constant (if m then 1 else 0)
  | x::xs=>map2 (if m then (·*·) else (·+·)) (f x) (fold m f xs)
theorem fold_value {I:Type} (f:I→Paid ℕ) (xs:List I):
    (fold true f xs).val=(xs.map (fun i=>(f i).val)).prod ∧ (fold false f xs).val=(xs.map (fun i=>(f i).val)).sum:=by
  induction xs with
  | nil=>exact ⟨rfl,rfl⟩
  | cons i xs ih=>simp only [fold,map2,if_true,Bool.false_eq_true,if_false,List.map_cons,List.prod_cons,List.sum_cons,ih.1,ih.2,and_self]
theorem fold_cost {I:Type} (m:Bool) (f:I→Paid ℕ) (xs:List I) (c:ℕ) (cap:∀i,(f i).ops≤c):(fold m f xs).ops≤1+xs.length*(c+1):=by
  induction xs with
  | nil=>simp only [fold,constant,List.length_nil,Nat.zero_mul,Nat.add_zero,le_refl]
  | cons i xs ih=>change (f i).ops+(fold m f xs).ops+1≤1+(xs.length+1)*(c+1);rw [Nat.add_mul,one_mul];have h:=cap i;omega
def collect {I:Type} (m:Bool) (v:Finset I) (f:I→Paid ℕ):Paid ℕ:=fold m f v.toList
theorem amount {I:Type} (v:Finset I) (f:I→Paid ℕ):
    (collect true v f).val=∏x∈v,(f x).val ∧ (collect false v f).val=∑x∈v,(f x).val:=by
  simpa only [collect,Finset.prod_map_toList,Finset.sum_map_toList] using fold_value f v.toList
theorem price {I:Type} (m:Bool) (v:Finset I) (f:I→Paid ℕ) (c:ℕ) (cap:∀i,(f i).ops≤c):(collect m v f).ops≤1+v.card*(c+1):=by
  simpa only [collect,Finset.length_toList] using fold_cost m f v.toList c cap
theorem divide_price (w a b d:ℕ):(PermissionDivisionSweep.rows_ w a b d).length≤30*(w+1)^2:=by
  rw [NormalBarrier.SparseWalshCI.BitRows.divide_length];nlinarith
end Paper7.FourCloneMoment.NaturalWork
#print axioms Paper7.FourCloneMoment.NaturalWork.price
#print axioms Paper7.FourCloneMoment.NaturalWork.divide_price
