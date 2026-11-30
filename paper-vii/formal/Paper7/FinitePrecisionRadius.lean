import Paper7.FinitePrecisionDepth
import Paper7.FinitePrecisionEffective

/-! A locally integral register of radius u gives k common low bits on
every raw cell of depth u+k. Cell-frozen selectors preserve local
integrality, and a full canonical section is constant after its c-bit read. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

variable {ι : Type} {side : ι→ℕ}

def Agree (u : ℕ) (x y : Box side) : Prop := ∀i,(x i).val ≡ (y i).val [MOD 2^u]

def Stable {A : Type} (u : ℕ) (f : Box side→A) : Prop := ∀x y,Agree u x y→f x=f y

theorem agree_mono {u v : ℕ} {x y : Box side} (h : u≤v) (e : Agree v x y) : Agree u x y :=
  fun i=>(e i).of_dvd (pow_dvd_pow 2 h)

theorem stable_mono {A : Type} {u v : ℕ} {f : Box side→A} (h : u≤v) (sf : Stable u f) :
    Stable v f := fun x y e=>sf x y (agree_mono h e)

theorem fits_agree (u : ℕ) (r n : ι→ℕ) (h : Fits side u r n) (x y : ClosedBox n) :
    Agree u (cellPoint u r n h x) (cellPoint u r n h y) := by
  intro i;simp [cellPoint,Nat.ModEq]

theorem stable_local {u w : ℕ} {f : Box side→Word w} (hf : Stable u f) : Local u w f := by
  intro r n h
  let z : ClosedBox n := fun _=>0
  let v := f (cellPoint u r n h z)
  have hv : (fun x=>f (cellPoint u r n h x))=(fun _=>v) := funext (fun x=>hf _ _ (fits_agree u r n h x z))
  rw [hv];simpa using WordGate.constant (side:=fun i=>n i+1) w (v.val:ℤ)

theorem local_select {u w : ℕ} {P : Box side→Prop} {f g : Box side→Word w}
    [DecidablePred P] (hP : ∀x y,Agree u x y→(P x↔P y)) (hf : Local u w f) (hg : Local u w g) :
    Local u w (fun x=>if P x then f x else g x) := by
  intro r n h
  let z : ClosedBox n := fun _=>0
  have hh (x : ClosedBox n) := hP _ _ (fits_agree u r n h x z)
  by_cases hp : P (cellPoint u r n h z)
  · have he (x) : P (cellPoint u r n h x) := (hh x).mpr hp
    simp only [he,if_true];exact hf r n h
  · have he (x) : ¬P (cellPoint u r n h x) := fun hx=>hp ((hh x).mp hx)
    simp only [he,if_false];exact hg r n h

private theorem eval_residues {w : ℕ} (P : MvPolynomial ι ℤ) (v t : ι→ℤ)
    (h : ∀i,(v i:Word w)=(t i:Word w)) :
    (MvPolynomial.eval v P : Word w)=(MvPolynomial.eval t P : Word w) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,h i]

theorem local_low_stable {u w k : ℕ} {f : Box side→Word w} (hf : Local u w f) (hk : k≤w) :
    Stable (u+k) (fun x=>narrow hk (f x)) := by
  intro x y e
  let r (i:ι) : Fin (2^u) := ⟨(x i).val%2^u,Nat.mod_lt _ (Nat.two_pow_pos u)⟩
  have e0 := agree_mono (Nat.le_add_right u k) e
  have hx (i) : ((x i).val:ℤ)≡((r i).val:ℤ) [ZMOD (2:ℤ)^u] := by
    have eq : (x i).val ≡(r i).val [MOD 2^u] := (Nat.mod_modEq _ _).symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr eq
  have hy (i) : ((y i).val:ℤ)≡((r i).val:ℤ) [ZMOD (2:ℤ)^u] := by
    have eq : (y i).val ≡(r i).val [MOD 2^u] := (e0 i).symm.trans (Nat.mod_modEq _ _).symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr eq
  obtain ⟨P,hP⟩ := maximal_class_program hf r
  change narrow hk (f x)=narrow hk (f y)
  rw [←hP x hx,←hP y hy,map_intCast,map_intCast]
  apply eval_residues
  intro i
  have h1 := congrArg (fun z=>z/2^u) (e i)
  change (x i).val%2^(u+k)/2^u=(y i).val%2^(u+k)/2^u at h1
  rw [pow_add,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h1
  rw [←show ((2^u:ℕ):ℤ)=(2:ℤ)^u by norm_cast,←Int.natCast_ediv,←Int.natCast_ediv,Int.cast_natCast,Int.cast_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1

theorem local_section {u c w : ℕ} {f : Box side→Word c} (hf : Local u c f) :
    Local (u+c) w (fun x=>EffectivePrecision.zeroExtend c w (f x)) := by
  apply stable_local
  intro x y h
  have he := local_low_stable hf (le_refl c) x y h
  have he' : f x=f y := by simpa [narrow] using he
  exact congrArg (EffectivePrecision.zeroExtend c w) he'

#print axioms local_select
#print axioms local_low_stable
#print axioms local_section

end Paper7.FinitePrecision
