import Paper7.SampleCurveShiftSeries
import Paper7.SampleCurveProgram
import Paper7.FinitePrecisionProgressionWeights

/-! The measured even progression, the terminal numerator modulo all a+k digits,
and its forced dyadic order after taking the top forward difference. -/

namespace Paper7.SampleCurve

open Finset FinitePrecision PromisePrecision MvPolynomial
open scoped BigOperators

def evenNodes (z:ℕ) : Finset ℕ := (range (z+1)).image (fun i=>2*i)

theorem even_card (z:ℕ) : (evenNodes z).card=z+1 := by
  rw [evenNodes,card_image_of_injective,card_range]
  intro x y h
  change 2*x=2*y at h
  omega

theorem even_mem {i z:ℕ} (h:i≤z) : 2*i∈evenNodes z :=
  mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩

theorem even_fits {z W:ℕ} (h:2*z≤W) : evenNodes z ⊆ range (W+1) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (by have := mem_range.mp hi;omega)

private theorem floor_even (s x:ℕ) : floorShift (s+1) (2*x)=floorShift s x := by
  unfold floorShift
  rw [Nat.pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0<2)]

/-- A progression witness can have arbitrary precision k and any surviving
difference order b<k. The eventual lower bound compares the *same* terminal numerator. -/
theorem even_lower {s k a z b:ℕ} (hb:b<k)
    (exactVal : ¬(2:ℤ)^(b+1) ∣ shiftDiff s z)
    (ht:PromisePrecision.Terminal (raw (evenNodes z)) [] k a fun x=>shifted (s+1) k x.val) :
    z+factOrder z≤a+b := by
  obtain ⟨P,hP⟩ := original_numerator (fun x:↥(evenNodes z) => floorShift (s+1) x.val) ht
  let F (x:UnaryBox (z+1)) : ℤ := floorShift s (x ()).val
  have rep : ProgressionNewton.Represented 0 2 (z+1) (a+k) (fun x => (2:ℤ)^a*F x) := by
    refine ⟨P,fun x=>?_⟩
    let i := (x ()).val
    have ht' := hP ⟨2*i,even_mem (show i≤z from Nat.le_of_lt_succ (x ()).isLt)⟩
    simpa only [raw,F,i,Nat.cast_mul,Nat.cast_ofNat,zero_add,floor_even] using ht'
  let last : UnaryBox (z+1) := fun _=>Fin.last z
  obtain ⟨t,cong⟩ := (ProgressionNewton.criterion ..).mp rep last
  rw [mixedDifference_scale,show mixedDifference F last=shiftDiff s z from unary_difference _ _ _] at cong
  change ((2:ℤ)^z*(z.factorial:ℤ))*t ≡ (2:ℤ)^a*shiftDiff s z [ZMOD (2:ℤ)^(a+k)] at cong
  by_contra! small
  let e := a+b+1
  have hdivN : 2^e ∣ ProgressionNewton.weight 1 z :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (ProgressionNewton.weight_positive 1 z)).mpr (by
      rw [ProgressionNewton.weight_order]
      change e≤1*z+factOrder z
      dsimp only [e];omega)
  have hdiv : (2:ℤ)^e ∣ (2:ℤ)^z*(z.factorial:ℤ) := by
    have hc : (2:ℤ)^e ∣ ((ProgressionNewton.weight 1 z:ℕ):ℤ) := by exact_mod_cast hdivN
    simpa only [ProgressionNewton.weight_cast,pow_one] using hc
  have c := cong.of_dvd (pow_dvd_pow (2:ℤ) (by dsimp only [e];omega : e≤a+k))
  have dr := Int.modEq_zero_iff_dvd.mp (c.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdiv t)))
  have ed : e=a+(b+1) := by dsimp [e];omega
  rw [ed,pow_add] at dr
  exact exactVal ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^a≠0)).mp dr)

theorem emit_polynomial {I S : Type*} (r:I→S→ℤ) (w:ℕ) (P:MvPolynomial I ℤ) :
    Program r [] w (observed r w P) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    convert Program.constant (raw:=r) [] w z using 1
    funext x;simp [observed]
  | add P Q hp hq =>
    convert hp.add hq using 1
    funext x;simp [observed]
  | mul_X P i hp =>
    convert hp.mul (Program.input (raw:=r) w i) using 1
    funext x;simp [observed]

theorem restricted_full {s k w:ℕ} (hk:0<k) (hw:s+k≤w) {S:Finset ℕ} (fit:S⊆range (2^w)) :
    PromisePrecision.Terminal (raw S) [] k (shiftPrice s k) fun x=>shifted s k x.val := by
  let a := shiftPrice s k
  have ht := (least_shift_exponent hk hw).1
  rw [Set.mem_setOf_eq,wordTerminal_iff_terminal,terminal_iff_numerator] at ht
  obtain ⟨P,hP⟩ := ht
  refine ⟨observed (raw S) (a+k) P,emit_polynomial ..,fun x=>?_⟩
  let z : UnaryBox (2^w) := fun _=>⟨x.val,mem_range.mp (fit x.property)⟩
  have congr := hP z
  change eval (fun _ : Unit=>(x.val:ℤ)) P ≡ 2^a*floorShift s x.val [ZMOD (2:ℤ)^(a+k)] at congr
  apply (wordShift_iff k a (floorShift s x.val) _).mpr
  have red := evaluateWord_residue (a+k) P z
  exact red.trans congr

#print axioms even_lower
#print axioms restricted_full

end Paper7.SampleCurve
