import Paper7.SampleCurveShiftSamples
import Paper7.SampleCurveMinimum

/-! The exact minimum number of observations of the entire shifted word.
Both attaining samples and all smaller subpromises use the original finite-word semantics. -/

namespace Paper7.SampleCurve

open Finset FinitePrecision PromisePrecision Polynomial
open TruncatedProbeMenu (Base reduce)

private theorem bound_interval (w:ℕ) : 2^w-1+1=2^w := Nat.sub_add_cancel (Nat.two_pow_pos _)

private theorem singleton_free {p:ℕ} (S:Finset ℕ) (hc:S.card≤1) (f:ℕ→Word p) :
    PromisePrecision.Terminal (raw S) [] p 0 fun x=>f x.val := by
  by_cases h:S.Nonempty
  · obtain ⟨i,hi⟩ := h
    let v : Base := (f i).val
    refine (terminal_numerator ..).2 ⟨C v,fun _=>v,fun _=>by simp,fun x=>?_⟩
    rw [(card_le_one.mp hc) x.val x.property i hi]
    simp [v]
  · exact (terminal_numerator ..).2 ⟨0,fun _=>0,fun x=>(h ⟨_,x.property⟩).elim,fun x=>(h ⟨_,x.property⟩).elim⟩

theorem shift_one {k w:ℕ} (hk:0<k) (hw:1+k≤w) :
    IsLeast (ForcingSizes (2^w-1) k 1 (shifted 1 k)) 2 := by
  let S := evenNodes 1
  have fit : S ⊆ range (2^w) := by
    rw [← bound_interval w]
    apply even_fits
    have e := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤w by omega)
    norm_num at e
    omega
  refine ⟨⟨S,by rwa [bound_interval],⟨0,even_mem (show 0≤1 by decide)⟩,even_card 1,?_,?_⟩,?_⟩
  · exact restricted_full hk hw fit
  · intro a ha
    have coeff : shiftDiff 0 1=1 := by norm_num [shiftDiff,floorShift,fwdDiff]
    have h := even_lower (s:=0) (z:=1) (b:=0) hk (by rw [coeff];norm_num) ha
    simpa [factOrder] using h
  · rintro n ⟨T,_,_,hc,hT⟩
    by_contra! small
    have incompatible := hT.2 (singleton_free T (by omega) (shifted 1 k))
    exact (by decide : ¬1≤0) incompatible

theorem shift_general {u k w:ℕ} (hk:0<k) (hw:u+2+k≤w) :
    IsLeast (ForcingSizes (2^w-1) k (shiftPrice (u+2) k) (shifted (u+2) k))
      (blockCount u k*2^u+1) := by
  let C := blockCount u k
  let z := C*2^u
  let b := C-2
  have bounds := count_bounds u k hk
  have cfit : 2≤C ∧ C≤k+1 := bounds
  have bk : b<k := by dsimp only [b];omega
  have ez : shiftEndpoint u b=z := by simp only [shiftEndpoint,b,Nat.sub_add_cancel cfit.1,z]
  have eD : shiftEndpoint (u+1) b=2*z := by
    simp only [shiftEndpoint,b,Nat.sub_add_cancel cfit.1,z,pow_succ]
    ring
  have first : firstOrder u k=2*z := by
    change C*2^(u+1)=2*(C*2^u)
    rw [pow_succ];ring
  have fullA : shiftPrice (u+2) k=z+factOrder z-b := by
    rw [←first_endpoint u k hk]
    change factOrder (shiftEndpoint (u+1) b)-b=_
    rw [eD]
    have eqn : factOrder (2*z)=factOrder z+z := Nat.factorization_factorial_mul Nat.prime_two
    omega
  have fit : evenNodes z ⊆ range (2^w) := by
    rw [←bound_interval w]
    apply even_fits
    have h := endpoint_fits bk (show (u+1)+1+k≤w from hw)
    rw [eD] at h
    omega
  refine ⟨⟨evenNodes z,by rwa [bound_interval],⟨0,even_mem (Nat.zero_le z)⟩,even_card z,?_,?_⟩,?_⟩
  · exact restricted_full hk hw fit
  · intro a ha
    have nc := (shiftEndpoint_content u b).2
    rw [ez] at nc
    have e := even_lower bk nc ha
    rw [fullA]
    omega
  · rintro n ⟨T,hT,_,hc,least⟩
    by_contra! small
    rw [bound_interval] at hT
    have cap : T.card≤firstOrder u k/2 := by
      rw [first,Nat.mul_div_cancel_left z (by decide : 0<2)]
      change n < z+1 at small
      omega
    have e := least.2 (cheaper hk hT cap)
    have pos := full_positive u k hk
    omega

theorem shift_two {k w:ℕ} (hk:0<k) (hw:2+k≤w) :
    IsLeast (ForcingSizes (2^w-1) k (shiftPrice 2 k) (shifted 2 k)) (2*((k+1)/2)+1) := by
  simpa [blockCount] using (shift_general (u:=0) hk hw)

theorem shift_three_or_more {s k w:ℕ} (hs:3≤s) (hk:0<k) (hw:s+k≤w) :
    IsLeast (ForcingSizes (2^w-1) k (shiftPrice s k) (shifted s k)) ((k+1)*2^(s-2)+1) := by
  have hu : s-2≠0 := by omega
  simpa [blockCount,hu,Nat.sub_add_cancel (show 2≤s by omega)] using
    (shift_general (u:=s-2) hk (by omega : s-2+2+k≤w))

#print axioms shift_one
#print axioms shift_two
#print axioms shift_three_or_more

end Paper7.SampleCurve
