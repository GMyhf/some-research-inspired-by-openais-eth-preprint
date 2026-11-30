import Paper7.AlgebraPermissionMixedModels
import Paper7.AlgebraPermissionSparseDepthGrowth

/-! Scalar, Cartesian unramified, and full-box capacities in terms of
one realized peak quotient exponent. No size of the actual sparse set
occurs in these estimates. -/
namespace Paper7.PermissionPeakCapacity
open Finset FinitePrecision SparseSchedule SparseProductFeatures

def exponent (B D t:ℕ):=(3*D+2)*B+2*D*t+(D*D+5*D+2)

theorem add_pow {x y a b:ℕ} (hx:x≤2^a) (hy:y≤2^b):x+y≤2^(a+b+1):=by
  have h:=Nat.add_le_add (hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b)))
    (hy.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)))
  rw [pow_succ];omega

theorem choose_cap {h p B:ℕ} (hs:h≤2^B) (ps:p≤2^B):(h+p-1).choose h≤2^((B+1)*h):=by
  have sum:h+p-1≤2^(B+1):=by rw [pow_succ];omega
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left sum h).trans_eq (pow_mul ..).symm)

theorem depth (L:List ℕ) (A:ℕ) (cap:∀a∈L,a≤A):depthOfSchedule L≤L.length*Nat.log 2 (A+1):=by
  induction L with
  | nil=>simp [depthOfSchedule]
  | cons a L ih=>
    have lt:=ih (fun b hb=>cap b (by simp [hb]))
    have ha:=Nat.log_mono_right (b:=2) (Nat.add_le_add_right (cap a (by simp)) 1)
    simpa only [depthOfSchedule,List.length_cons,Nat.succ_mul] using Nat.add_le_add lt ha

theorem full {h p B D A:ℕ} (sz:Fin h→ℕ) (L:List ℕ) (hp:0<p) (hh:h≤2^B) (pp:p≤2^B)
    (d:L.length≤D) (cap:∀a∈L,a≤A):Fintype.card (ReceiverCells.Feature sz (depthOfSchedule L) p)≤2^(h*exponent B D (Nat.log 2 (A+1))):=by
  let t:=Nat.log 2 (A+1)
  have Dcap:= (depth L A cap).trans (Nat.mul_le_mul_right t d)
  have price:=ReceiverCells.feature_count sz (depthOfSchedule L) p hp
  simp only [Fintype.card_fin] at price
  have h_:=Nat.mul_le_mul (Nat.le_refl (2^(h*(depthOfSchedule L+1)))) (choose_cap hh pp)
  apply price.trans (h_.trans _);rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change h*(depthOfSchedule L+1)+(B+1)*h≤h*exponent B D t
  rw [show h*(depthOfSchedule L+1)+(B+1)*h=h*(depthOfSchedule L+1+(B+1)) by ring]
  apply Nat.mul_le_mul_left
  unfold exponent;nlinarith [Nat.zero_le (D*B),Nat.zero_le (D*t),Nat.zero_le (D*D)]

theorem one_factor {q p B A D a:ℕ} (L:List ℕ) (d:L.length≤D) (qs:q≤2^B) (ps:p≤2^B)
    (caps:∀s∈L,s≤A) (aA:a≤A):
    1+q*(q-1)*a*(p+L.sum)≤2^(3*B+D+2*Nat.log 2 (A+1)+4):=by
  let t:=Nat.log 2 (A+1)
  have al:A≤2^(t+1):= (Nat.le_succ A).trans (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide:1<2) (A+1)))
  have dl:D≤2^D:=Nat.le_of_lt Nat.lt_two_pow_self
  have ls:L.sum≤2^(D+(t+1)):= (SparseDepthGrowth.total L A caps).trans ((Nat.mul_le_mul (d.trans dl) al).trans_eq (pow_add 2 D (t+1)).symm)
  have P:=add_pow ps ls
  have base :=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul qs ((Nat.sub_le q 1).trans qs)) (aA.trans al)) P
  have e_:2^B*2^B*2^(t+1)*2^(B+(D+(t+1))+1)=2^(3*B+D+2*t+3):=by simp only [←pow_add];congr 1;ring
  rw [e_] at base
  change 1+q*(q-1)*a*(p+L.sum)≤2^(3*B+D+2*t+4)
  rw [show 3*B+D+2*t+4=(3*B+D+2*t+3)+1 by omega,pow_succ]
  have pos:0<2^(3*B+D+2*t+3):=pow_pos (by decide) _;omega

theorem schedule_bound (q P:ℕ) (L:List ℕ) (E:ℕ) (cap:∀a∈L,1+q*(q-1)*a*P≤2^E):bound q P L≤2^(E*L.length):=by
  induction L with
  | nil=>simp [bound]
  | cons a L ih=>
    have h:=Nat.mul_le_mul (cap a (by simp)) (ih (fun b hb=>cap b (by simp [hb])))
    simp only [bound,List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ,pow_add] at *
    simpa only [Nat.mul_comm (2^E)] using h

theorem sparse {h q p B A D:ℕ} (L:List ℕ) (d:L.length≤D) (hs:h≤2^B) (qs:q≤2^B) (ps:p≤2^B)
    (caps:∀s∈L,s≤A):Amount h q p L≤2^(h*exponent B D (Nat.log 2 (A+1))):=by
  let t:=Nat.log 2 (A+1)
  let E:=3*B+D+2*t+4
  have per:=schedule_bound q (p+L.sum) L E (fun a ha=>one_factor L d qs ps caps (caps a ha))
  have many:bound q (p+L.sum) L≤2^(E*D):=per.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left E d))
  have qh:q^h≤2^(B*h):=(Nat.pow_le_pow_left qs _).trans_eq (pow_mul ..).symm
  have block:(bound q (p+L.sum) L)^h≤2^((E*D)*h):=(Nat.pow_le_pow_left many _).trans_eq (pow_mul ..).symm
  apply (Nat.mul_le_mul (Nat.mul_le_mul qh (choose_cap hs ps)) block).trans
  simp only [←pow_add];apply Nat.pow_le_pow_right (by decide);change B*h+(B+1)*h+(E*D)*h≤h*exponent B D t
  dsimp [E,exponent];nlinarith [Nat.zero_le (D*h)]

theorem scalar (p:ℕ) (L:List ℕ):2*p*bound 2 (p+L.sum) L=Amount 1 2 p L:=by simp [Amount]

#print axioms full
#print axioms sparse
#print axioms scalar
end Paper7.PermissionPeakCapacity
