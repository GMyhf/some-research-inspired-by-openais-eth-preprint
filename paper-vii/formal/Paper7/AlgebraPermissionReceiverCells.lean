import Paper7.FinitePrecisionSchedule
import Paper7.FinitePrecisionSparseBounds

/-! Nonempty dyadic cells of the actual independent message box. Their
normalized boxes have exact, possibly different side lengths. -/
namespace Paper7.ReceiverCells
open Finset FinitePrecision
variable {I:Type} {side:I→ℕ}
abbrev Cell (side:I→ℕ) (u:ℕ):=(i:I)→Fin (min (side i) (2^u))
def origin {u:ℕ} (r:Cell side u) (i:I):ℕ:=(r i).val
def last {u:ℕ} (r:Cell side u) (i:I):ℕ:=(side i-1-origin r i)/2^u

theorem fits {u:ℕ} (r:Cell side u):Fits side u (origin r) (last r):=by
  intro i
  have hi:origin r i<side i:=(r i).isLt.trans_le (min_le_left ..)
  have div_:=Nat.mul_div_le (side i-1-origin r i) (2^u)
  change origin r i+2^u*((side i-1-origin r i)/2^u)<side i
  omega

def point {u:ℕ} (r:Cell side u):ClosedBox (last r)→Box side:=cellPoint u (origin r) _ (fits r)
def cell (u:ℕ) (x:Box side):Cell side u:=fun i=>
  ⟨(x i).val%2^u,lt_min ((Nat.mod_le ..).trans_lt (x i).isLt) (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
def normalize (u:ℕ) (x:Box side):ClosedBox (last (cell u x)):=fun i=>⟨(x i).val/2^u,by
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos u)).mpr
  have law:=Nat.mod_add_div (x i).val (2^u)
  have upper: (x i).val<side i:=(x i).isLt
  change ((x i).val/2^u)*2^u≤side i-1-(x i).val%2^u
  rw [mul_comm];omega⟩

theorem gather (u:ℕ) (x:Box side):point (cell u x) (normalize u x)=x:=by
  funext i
  exact Fin.ext (Nat.mod_add_div ..)

theorem row {u:ℕ} (r:Cell side u) (y:ClosedBox (last r)):cell u (point r y)=r:=by
  funext i;apply Fin.ext
  have small:origin r i<2^u:=(r i).isLt.trans_le (min_le_right ..)
  change (origin r i+2^u*(y i).val)%2^u=origin r i
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem normalized {u:ℕ} (r:Cell side u) (y:ClosedBox (last r)) (i:I):
    ((point r y i).val/2^u)=(y i).val:=by
  have small:origin r i<2^u:=(r i).isLt.trans_le (min_le_right ..)
  change (origin r i+2^u*(y i).val)/2^u=_
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,zero_add]

variable [Fintype I] [DecidableEq I]
abbrev Feature (side:I→ℕ) (u p:ℕ):=Σr:Cell side u,{k:ClosedBox (last r)//retained p k}

theorem cell_count (side:I→ℕ) (u:ℕ):Fintype.card (Cell side u)≤2^(Fintype.card I*u):=by
  let map_ (r:Cell side u) (i:I):Fin (2^u):=⟨(r i).val,(r i).isLt.trans_le (min_le_right ..)⟩
  have inj:Function.Injective map_:=by intro a b eq_;funext i;exact Fin.ext (congrArg (fun z:Fin (2^u)=>z.val) (congrFun eq_ i))
  simpa [Fintype.card_fun,←pow_mul,mul_comm] using Fintype.card_le_of_injective _ inj

theorem feature_count (side:I→ℕ) (u p:ℕ) (positive:0<p):Fintype.card (Feature side u p)≤
    2^(Fintype.card I*(u+1))*(Fintype.card I+p-1).choose (Fintype.card I):=by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑_r:Cell side u,2^(Fintype.card I)*(Fintype.card I+p-1).choose (Fintype.card I):=
      sum_le_sum (fun r _=>retained_count_bound p positive (last r))
    _=Fintype.card (Cell side u)*(2^(Fintype.card I)*(Fintype.card I+p-1).choose (Fintype.card I)):=by simp
    _≤2^(Fintype.card I*u)*(2^(Fintype.card I)*(Fintype.card I+p-1).choose (Fintype.card I)):=Nat.mul_le_mul_right _ (cell_count side u)
    _=2^(Fintype.card I*(u+1))*(Fintype.card I+p-1).choose (Fintype.card I):=by rw [←mul_assoc,←pow_add,Nat.mul_succ]

#print axioms gather
#print axioms row
#print axioms feature_count
end Paper7.ReceiverCells
