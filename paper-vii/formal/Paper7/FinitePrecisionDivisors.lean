import Paper7.FinitePrecisionGuarded

/-! Fixed-valuation division on a realized branch, and a concrete
non-rectangular promise on which global logarithmic-radius bounds fail. -/

namespace Paper7.FinitePrecision

variable {ι : Type} {side : ι → ℕ}

theorem register_valued_division {r : Region side} {u v a w : ℕ} {f s : Box side → Word (a+w)}
    (hn : Register side r u (a+w) f) (hs : Register side r v (a+w) s)
    (legalN : ∀x,r.holds x → 2^a∣(f x).val) (legalD : ∀x,r.holds x → 2^a∣(s x).val)
    (unit : ∀x,r.holds x → IsUnit (publicShift w a (s x))) :
    Register side r (max r.depth (max u v)+Nat.log 2 (a+1)) w
      (fun x=>EffectivePrecision.valuedDiv w a (f x) (s x)) := by
  let hN := Register.shift hn legalN
  let hS := Register.shift hs legalD
  have inv := Register.reciprocal (g:=fun x=>Ring.inverse (publicShift w a (s x))) hS
    (fun x h=>Ring.mul_inverse_cancel _ (unit x h))
  have product := Register.mul hN inv
  have he : max r.depth (max (max r.depth u + Nat.log 2 (a+1))
      (max r.depth (max r.depth v + Nat.log 2 (a+1))))=
      max r.depth (max u v)+Nat.log 2 (a+1) := by omega
  rw [←he]
  exact product

def differencePromise (a : ℕ) (x y : Word (a+1)) : Prop :=
  narrow (Nat.le_add_right a 1) x=narrow (Nat.le_add_right a 1) y

theorem difference_legal (a : ℕ) (x y : Word (a+1)) :
    differencePromise a x y ↔ 2^a∣(x-y).val := by
  rw [differencePromise,←sub_eq_zero,←map_sub,EffectivePrecision.narrow_val,ZMod.natCast_eq_zero_iff]

private theorem log_small (a : ℕ) (ha : 3≤a) : Nat.log 2 (a+1)+1≤a := by
  have hh : a+1<2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ];omega
  exact (Nat.log_lt_iff_lt_pow (by decide) (by omega : a+1≠0)).mpr hh

theorem proper_promise_counterexample (a : ℕ) (ha : 3≤a) :
    let k := Nat.log 2 (a+1)+1
    let h : k≤a+1 := (log_small a ha).trans (Nat.le_add_right a 1)
    let x : Word (a+1) := (2^a:ℕ)
    differencePromise a 0 0 ∧ differencePromise a x 0 ∧
      narrow h x=narrow h (0:Word (a+1)) ∧
      publicShift 1 a ((0:Word (a+1))-0)=0 ∧ publicShift 1 a (x-0)=1 := by
  let k := Nat.log 2 (a+1)+1
  have hm (c:ℕ) (hc:c≤a) : ((2^a:ℕ):Word c)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 hc)
  simp only [differencePromise,map_zero,map_natCast,sub_zero]
  refine ⟨True.intro,hm a le_rfl,hm k (log_small a ha),by simp [publicShift],?_⟩
  rw [EffectivePrecision.publicShift_nat,Nat.div_self (Nat.two_pow_pos a),Nat.cast_one]

#print axioms register_valued_division
#print axioms proper_promise_counterexample

end Paper7.FinitePrecision
