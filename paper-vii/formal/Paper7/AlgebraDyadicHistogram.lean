import Paper7.AlgebraHermitePole
import Mathlib.Data.Nat.ModEq

/-! Finite distribution of common low bits on the source residue
mesh, and the exact finite square-moment estimate needed by tapered
two-adic Hermite interpolation. -/

namespace Paper7.NativeHistogram

open NativeCauchy NativePole FinitePrecision Finset
open scoped BigOperators

variable {m : ℕ}

def ball (o : Word m) (s : ℕ) := {q : Word m // q.val % 2^s=o.val % 2^s}

def ballEquiv (o : Word m) {s : ℕ} (hs : s≤m) : ball o s ≃ Fin (2^(m-s)) where
  toFun q := ⟨q.val.val/2^s,by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
    rw [←pow_add,Nat.sub_add_cancel hs]
    exact q.val.val_lt⟩
  invFun j :=
    let q := o.val%2^s+2^s*j.val
    have lt : q<2^m := by
      have h1 := Nat.mod_lt o.val (Nat.two_pow_pos s)
      have h2 := Nat.mul_le_mul_left (2^s) (Nat.succ_le_of_lt j.isLt)
      rw [←pow_add,Nat.add_sub_of_le hs] at h2
      dsimp [q]; rw [Nat.mul_succ] at h2; omega
    ⟨(q:Word m),by rw [ZMod.val_natCast_of_lt lt]; dsimp [q]; simp⟩
  left_inv q := by
    apply Subtype.ext; apply ZMod.val_injective
    have e : o.val%2^s+2^s*(q.val.val/2^s)=q.val.val := by
      exact (congrArg (fun v=>v+2^s*(q.val.val/2^s)) q.property.symm).trans (Nat.mod_add_div _ _)
    simp only [ZMod.val_natCast,e,Nat.mod_eq_of_lt q.val.val_lt]
  right_inv j := by
    apply Fin.ext
    have h1 := Nat.mod_lt o.val (Nat.two_pow_pos s)
    have h2 := Nat.mul_le_mul_left (2^s) (Nat.succ_le_of_lt j.isLt)
    rw [←pow_add,Nat.add_sub_of_le hs] at h2
    rw [Nat.mul_succ] at h2
    have h3 : o.val%2^s+2^s*j.val<2^m := by omega
    change ((↑(o.val % 2^s+2^s*j.val):Word m).val/2^s)=j.val
    rw [ZMod.val_natCast_of_lt h3,Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),Nat.div_eq_of_lt h1,zero_add]

theorem level_ball (o q : Word m) (s : ℕ) :
    q.val%2^s=o.val%2^s ↔ q=o ∨ s≤level o q := by
  change q.val ≡ o.val [MOD 2^s] ↔ _
  rw [Nat.modEq_iff_dvd,Nat.cast_pow]
  change (2:ℤ)^s∣gap o q ↔ _
  rw [show (2:ℤ)^s∣gap o q ↔ gap o q=0 ∨ s≤padicValInt 2 (gap o q) from padicValInt_dvd_iff (p:=2) s _]
  have hn : gap o q=0 ↔ q=o := ⟨fun h=>by apply ZMod.val_injective; unfold gap at h; omega,
    by rintro rfl;simp [gap]⟩
  rw [hn];rfl

theorem level_lt {o q : Word m} (h:o≠q) : level o q<m := by
  by_contra! hm
  have he := (level_ball o q m).mpr (.inr hm)
  rw [Nat.mod_eq_of_lt q.val_lt,Nat.mod_eq_of_lt o.val_lt] at he
  exact h (ZMod.val_injective _ he).symm

theorem tail_le (o : Word m) {s : ℕ} (hs:s≤m) (T:Finset (Word m))
    (good:∀q∈T,s≤level o q) : T.card≤2^(m-s) := by
  classical
  let f (q : T) : ball o s := ⟨q.val,(level_ball o q s).mpr (.inr (good q q.property))⟩
  have inj : Function.Injective f := fun x y e=>Subtype.ext (congrArg (fun b:ball o s=>b.val) e)
  have le := Fintype.card_le_of_injective _ ((ballEquiv o hs).injective.comp inj)
  simpa only [Fintype.card_coe,Fintype.card_fin] using le

theorem squares (z : ℕ) : (∑j∈range z,(2*j+1))=z^2 := by
  induction z with
  | zero => simp
  | succ z ih => rw [sum_range_succ,ih];ring

theorem geometric_weights (r : ℕ) :
    (∑j∈range r,(2*j+1)*2^(r-(j+1)))+2*r+3=3*2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,pow_succ]
    have step : (∑j∈range r,(2*j+1)*2^(r+1-(j+1)))=2*(∑j∈range r,(2*j+1)*2^(r-(j+1))) := by
      rw [mul_sum];apply sum_congr rfl; intro j hj; have h:=mem_range.mp hj
      rw [show r+1-(j+1)=(r-(j+1))+1 from by omega,pow_succ];ring
    rw [step, Nat.sub_self,pow_zero,mul_one]
    omega

theorem square_moment (o : Word m) (T:Finset (Word m)) (nz : ∀q∈T,o≠q)
    (i : ℕ) (hi:i≤m) :
    (∑q∈T,(level o q-i)^2)≤3*2^(m-i) := by
  classical
  let r := m-i
  have localSum (q:Word m) (hq:q∈T) : (level o q-i)^2=
      ∑j∈range r,if i+j+1≤level o q then 2*j+1 else 0 := by
    rw [←squares,←sum_filter]
    congr 1
    ext j
    have hh := level_lt (nz q hq)
    simp only [mem_range,mem_filter,r]
    omega
  calc
    _=∑j∈range r,∑q∈T,if i+j+1≤level o q then 2*j+1 else 0 := by
      rw [sum_congr rfl localSum,Finset.sum_comm]
    _≤∑j∈range r,(2*j+1)*2^(r-(j+1)) := by
      apply sum_le_sum;intro j hj; have hj':=mem_range.mp hj
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.mul_comm]
      apply Nat.mul_le_mul_left
      have hm : i+j+1≤m := by dsimp [r] at hj';omega
      have h := tail_le o hm (T.filter (fun q=>i+j+1≤level o q)) (fun q h=> (mem_filter.mp h).2)
      have e : m-(i+j+1)=r-(j+1) := by dsimp [r];omega
      rwa [e] at h
    _≤_ := by have e:=geometric_weights r;change _≤3*2^r;omega

#print axioms ballEquiv
#print axioms level_ball
#print axioms square_moment

end Paper7.NativeHistogram
