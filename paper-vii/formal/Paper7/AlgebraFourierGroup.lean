import Paper7.AlgebraFourierSine
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! The effective word group, the weighted additive pairing, and exact
uniformity on each row with an odd maximum-width coordinate. -/

namespace Paper7.FourierGroup

open scoped BigOperators

abbrev Word (l : ℕ) := ZMod (2^l)
abbrev Group {r : ℕ} (l : Fin r→ℕ) := (i : Fin r)→Word (l i)

def digits (l : ℕ) : Word l ≃ Fin (2^l) where
  toFun z := ⟨z.val,ZMod.val_lt _⟩
  invFun z := z.val
  left_inv := ZMod.natCast_zmod_val
  right_inv z := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt z.isLt])

noncomputable def scale {K l : ℕ} (hl : l≤K) : Word l →+ Word K :=
  let f : ℤ→+Word K := (AddMonoidHom.mulLeft ((2:Word K)^(K-l))).comp (Int.castAddHom _)
  ZMod.lift (2^l) ⟨f,by
    change (2:Word K)^(K-l)*((↑(2^l:ℕ):ℤ):Word K)=0
    push_cast; rw [←pow_add,Nat.sub_add_cancel hl]
    exact_mod_cast ZMod.natCast_self (2^K)⟩

@[simp] theorem scale_nat {K l : ℕ} (hl : l≤K) (a : ℕ) :
    scale hl (a:Word l)=(2:Word K)^(K-l)*a := by
  rw [show (a:Word l)=((a:ℤ):Word l) by simp,scale,ZMod.lift_coe]
  simp

@[simp] theorem scale_self (K : ℕ) (u : Word K) : scale (le_refl K) u=u := by
  rw [←ZMod.natCast_zmod_val u,scale_nat]; simp

noncomputable def phase {r K : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤K) (u : Group l) :
    Group l →+ Word K where
  toFun v := ∑i,scale (h i) (v i*u i)
  map_zero' := by simp
  map_add' v w := by simp [add_mul,Finset.sum_add_distrib]

theorem phase_nat {r K : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤K) (u v : Group l) :
    phase h u v=((∑i,2^(K-l i)*(u i).val*(v i).val:ℕ):Word K) := by
  dsimp only [phase,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have hv : v i*u i=(((v i).val*(u i).val:ℕ):Word (l i)) := by push_cast; simp
  rw [hv,scale_nat]; push_cast; ring

theorem group_card {r : ℕ} (l : Fin r→ℕ) : Fintype.card (Group l) = 2^(∑i,l i) := by
  simp [Group,Word,Fintype.card_pi,Finset.prod_pow_eq_pow_sum]

def good {r : ℕ} (K : ℕ) (l : Fin r→ℕ) (u : Group l) := ∃i,l i=K ∧ (u i).val%2=1

private theorem scale_surj {k l : ℕ} (h : l≤k) (e : l=k) : Function.Surjective (scale h) := by
  subst k
  exact fun x => ⟨x,scale_self _ x⟩

theorem phase_surj {r K : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤K) (u : Group l)
    (hg : good K l u) : Function.Surjective (phase h u) := by
  classical
  obtain ⟨i,hi,hu⟩ := hg
  have hc : (u i).val.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu)
  have hh : IsUnit (u i) := by
    rw [←ZMod.natCast_zmod_val (u i),ZMod.isUnit_iff_coprime]
    exact hc.pow_right _
  have hscale := scale_surj (h i) hi
  intro z
  obtain ⟨b,hb⟩ := hscale z
  obtain ⟨w,hw⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp hh).surjective b
  refine ⟨Pi.single i w,?_⟩
  change (∑j,scale (h j) ((Pi.single i w : Group l) j*u j))=z
  rw [Finset.sum_eq_single i]
  · simpa [Pi.single_eq_same,hw] using hb
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem uniform {A B : Type*} [Fintype A] [Fintype B] [AddGroup A] [AddGroup B]
    (g : A→+B) (hg : Function.Surjective g) (f : B→ℝ) :
    (Fintype.card B:ℝ)*(∑v,f (g v))=(Fintype.card A:ℝ)*(∑k,f k) := by
  have hshift (k : B) : (∑v,f (g v+k))=∑v,f (g v) := by
    obtain ⟨b,rfl⟩ := hg k
    have he := Equiv.sum_comp (Equiv.addRight b) (fun v => f (g v))
    change (∑v,f (g (v+b)))=_ at he
    simpa only [map_add] using he
  calc
    _ = ∑k : B,∑v,f (g v+k) := by simp_rw [hshift]; simp
    _ = ∑v : A,∑k,f (g v+k) := Finset.sum_comm
    _ = _ := by
      have hv (v : A) : (∑k,f (g v+k))=∑k,f k := Equiv.sum_comp (Equiv.addLeft (g v)) f
      simp_rw [hv]; simp

theorem word_sample_sum (j : ℕ) :
    (∑k : Word (j+1),|FourierSine.sample (2^j) k.val|)=(2^(j+1):ℕ)*FourierSine.mean (2^j) := by
  let f (k : Fin (2^(j+1))) := |FourierSine.sample (2^j) k.val|
  have he := (digits (j+1)).sum_comp f
  change (∑k : Word (j+1),f (digits _ k))=_
  rw [he]
  change (∑k : Fin (2^(j+1)),|FourierSine.sample (2^j) k.val|)=_
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |FourierSine.sample (2^j) k|)]
  rw [show 2^(j+1)=2^j+2^j by rw [pow_succ]; omega,FourierSine.sum_abs (Nat.two_pow_pos j)]
  push_cast; ring

theorem row_mass {r j : ℕ} {l : Fin r→ℕ} (h : ∀i,l i≤j+1) (u : Group l) (hu : good (j+1) l u) :
    (∑v,|FourierSine.sample (2^j) (phase h u v).val|)=(Fintype.card (Group l):ℝ)*FourierSine.mean (2^j) := by
  have hh := uniform (phase h u) (phase_surj h u hu) (fun a => |FourierSine.sample (2^j) a.val|)
  rw [word_sample_sum] at hh
  simp only [Word,ZMod.card] at hh
  have hz : (0:ℝ)<(2^(j+1):ℕ) := by positivity
  exact (mul_left_cancel₀ hz.ne' (hh.trans (by ring)))

#print axioms phase_nat
#print axioms phase_surj
#print axioms uniform
#print axioms row_mass

end Paper7.FourierGroup
