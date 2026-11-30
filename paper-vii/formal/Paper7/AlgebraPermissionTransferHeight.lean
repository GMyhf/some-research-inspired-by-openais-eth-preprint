import Paper7.AlgebraPermissionTransferRank
import Paper7.AlgebraPermissionClausePath
import Paper7.AlgebraPermissionUniversalPathHeight

/-! Explicit bit-length bounds for every actual integer query matrix,
every monomial evaluation, and every square minor used in rational
elimination. The bounds hold before any oracle answer is seen. -/
namespace Paper7.PermissionTransferHeight
open Finset PermissionClauseTransfer PermissionClausePath PermissionTransferRank
open scoped Classical BigOperators
abbrev ZM:=Matrix Bool Bool ℤ

theorem letter (i:Fin 3) (s t:Bool):|transfer i s t|≤29:=by
  rw [values];fin_cases i <;> cases s <;> cases t <;> decide

theorem times (A B:ZM) (a b:ℤ) (ha:∀i j,|A i j|≤a) (hb:∀i j,|B i j|≤b)
    (i j:Bool):|(A*B) i j|≤2*(a*b):=by
  rw [Matrix.mul_apply,Fintype.sum_bool]
  apply (abs_add_le ..).trans
  have pos:0≤a:=(abs_nonneg (A false false)).trans (ha false false)
  have each (k:Bool):|A i k*B k j|≤a*b:=by
    rw [abs_mul];exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) pos
  linarith [each true,each false]

theorem word (L:List (Fin 3)) (i j:Bool):|product L i j|≤(2:ℤ)^(6*L.length):=by
  induction L generalizing i j with
  | nil=>simp [product,Matrix.one_apply];split <;> norm_num
  | cons s L ih=>
    change |(transfer s*product L) i j|≤_
    apply (times _ _ 29 _ (letter s) ih i j).trans
    rw [List.length_cons,show 6*(L.length+1)=6+6*L.length by omega,pow_add]
    have pos:0≤(2:ℤ)^(6*L.length):=by positivity
    norm_num;nlinarith

def bits (h:ℕ):ℕ:=4+36*h

theorem matrix {h:ℕ} (s:Sample h) (i j:Bool):
    |(PermissionUniversalPath.mat*product (letters s.1.val s.2.1.val s.2.2.val)) i j|≤(2:ℤ)^(bits h):=by
  let L:=letters s.1.val s.2.1.val s.2.2.val
  apply (times _ _ 5 _ PermissionUniversalPathHeight.entry (word L) i j).trans
  have lim:6*L.length≤36*h:=Nat.le_trans (Nat.mul_le_mul_left 6 (length s.1 s.2.1 s.2.2)) (by omega)
  have power: (2:ℤ)^(6*L.length)≤2^(36*h):=pow_le_pow_right₀ (by norm_num) lim
  rw [bits,pow_add];norm_num
  nlinarith only [power,show 0≤(2:ℤ)^(36*h) from by positivity]

noncomputable def monomial {h:ℕ} (A:ZM) (m:Col h):ℤ:=∏i:Fin 4,PermissionTransferGrid.flat A i^expn m i

theorem entries {h:ℕ} (A:ZM) (bound:∀i j,|A i j|≤(2:ℤ)^bits h) (m:Col h):
    |monomial A m|≤(2:ℤ)^(bits h*h):=by
  rw [monomial,abs_prod];simp_rw [abs_pow]
  apply (prod_le_prod (s:=univ) (fun _ _=>by positivity)
    (fun i _=>pow_le_pow_left₀ (abs_nonneg _) (bound (PermissionTransferGrid.positions i).1 (PermissionTransferGrid.positions i).2) (expn m i))).trans_eq
  rw [prod_pow_eq_pow_sum,←pow_mul,exponent]

variable {I:Type} [Fintype I] [DecidableEq I]
theorem minor (A:Matrix I I ℤ) (b:ℕ) (bound:∀i j,|A i j|≤(2:ℤ)^b):
    |A.det|≤(2:ℤ)^((Fintype.card I)*(b+Nat.clog 2 (Fintype.card I))):=by
  classical
  let d:=Fintype.card I
  have term (σ:Equiv.Perm I):|((Equiv.Perm.sign σ:ℤ)*∏i:I,A (σ i) i)|≤((2:ℤ)^b)^d:=by
    rw [abs_mul,Equiv.Perm.sign_abs,one_mul,abs_prod]
    simpa only [prod_const,card_univ] using prod_le_prod (s:=univ) (fun i _=>abs_nonneg (A (σ i) i)) (fun i _=>bound (σ i) i)
  have fac:(d.factorial:ℤ)≤((2:ℤ)^Nat.clog 2 d)^d:=by
    exact_mod_cast (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide:1<2) d) d)
  rw [Matrix.det_apply']
  calc _≤_ :=(abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ) (fun σ _=>term σ))
       _=(d.factorial:ℤ)*((2:ℤ)^b)^d:=by simp [d,Fintype.card_perm]
       _≤((2:ℤ)^Nat.clog 2 d)^d*((2:ℤ)^b)^d:=mul_le_mul_of_nonneg_right fac (by positivity)
       _=_:=by rw [←mul_pow,←pow_add,←pow_mul];congr 1;dsimp [d];ring

#print axioms matrix
#print axioms entries
#print axioms minor
end Paper7.PermissionTransferHeight
