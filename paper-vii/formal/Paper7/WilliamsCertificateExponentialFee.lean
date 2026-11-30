import Paper7.WilliamsCertificateWitnessScale
import Paper7.WilliamsCertificateShifted

namespace Paper7.WilliamsCertificate
open ReductionLanguages CircuitLanguages.Preparation.CountCompiler.ExactWidth Filter
def diskFee (K e M l n s:ℕ):ℕ:=K*(price M l n s+1)^e
theorem scaled_clock (A:ℕ) (pos:0<A) (f:ℕ→ℕ) (small:Sublinear f) (K e M l W b:ℕ):
    ∃J:ℕ,0<J ∧ ∀H B d:ℕ,∀ᶠn:ℕ in atTop,
    let S:=fun m:ℕ=>2^(m/J+H)
    let setup:=fun m:ℕ=>B*(m+1)^d+1+W*(allowance J H m+1)^b
    fullFee setup S (fun m=>price M l m (S m)) K e A f n≤2^n:=by
  let tmp:=fun R:ℕ=>M*(R+1)^l
  let P:=fun R:ℕ=>1+W*(R+1)^b+1+(2*R+2+1)+(tmp R+1+K*(tmp R+1)^e+5)
  have poly:PolyBound P:=by
    unfold P tmp
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,g,cap⟩:=poly
  obtain ⟨J,jp,run_⟩:=squeezed C g 4 (by decide)
  refine ⟨J,jp,?_⟩;intro H B d
  filter_upwards [run_ H (2*(H+J)+2), poly_floor (P:=fun n:ℕ=>B*(n+1)^d) ⟨B,d,fun _=>le_rfl⟩ (by decide:0<4),
    eps_width A pos f small 4 (by decide),eventually_ge_atTop 4] with n big little short large
  dsimp only
  let s:=2^(n/J+H);let R:=allowance J H n;let Z:=2^(f (width A n))
  have sum_:R=2*(H+J)+2+n+s:=by unfold R allowance s;omega
  have top:P R≤2^(n/4):=(cap R).trans (by rwa [sum_])
  have qr:n+s≤R:=by rw [sum_];omega
  have sc:s≤R:=(Nat.le_add_left ..).trans qr
  have mid:price M l n s≤tmp R:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right qr 1) _)
  have p_:K*(price M l n s+1)^e≤K*(tmp R+1)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right mid 1) _)
  let a:=1+W*(R+1)^b+1+(2*R+2+1)+(tmp R+1+5)
  have az:a≤a*Z:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have moved:a+K*(tmp R+1)^e*Z≤P R*Z:=by
    rw [show P R=a+K*(tmp R+1)^e by unfold P a;ring,Nat.add_mul];omega
  have cap_:=Nat.mul_le_mul_right Z p_
  have ticket:fullFee (fun m=>B*(m+1)^d+1+W*(allowance J H m+1)^b) (fun m=>2^(m/J+H))
      (fun m=>price M l m (2^(m/J+H))) K e A f n ≤ B*(n+1)^d+P R*Z:=by
    change B*(n+1)^d+1+W*(R+1)^b+1+(2*s+2+1)+(price M l n s+1+K*(price M l n s+1)^e*Z+5)≤_
    have more:=Nat.mul_le_mul_left 2 sc;dsimp only [a] at moved;omega
  have both:P R*Z≤2^(n/4+n/4):=by rw [pow_add];exact Nat.mul_le_mul top (Nat.pow_le_pow_right Nat.zero_lt_two short)
  have left:2^(n/4)≤2^(n/4+n/4):=Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right ..)
  apply ticket.trans ((Nat.add_le_add little both).trans _)
  have twice:2^(n/4)+2^(n/4+n/4)≤2^(n/4+n/4+1):=by rw [pow_succ];omega
  exact twice.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.scaled_clock
