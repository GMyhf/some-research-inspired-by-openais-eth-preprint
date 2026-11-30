import Paper7.NormalBarrierSparseWalshCITapeOriginalSpectrum
import Paper7.NormalBarrierSparseWalshCIDimensionRate
import Paper7.NormalBarrierSparseWalshCICondenserRate

/-! Polynomial factors in the length of an arbitrarily oversized
binary cap can be paid with half the fixed positive sparsity slack.
The final source polynomial only uses the original wires and gates. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open Condenser Condenser.Parameters NativeDfsControl NativeDfsControl.Files CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem cap_growth (δ:ℝ) (pos:0<δ) (e:ℕ) :
    ∃C:ℝ,0<C ∧ ∀s:ℕ,0<s → ((s.log2:ℝ)+4)^e≤C*(s:ℝ)^δ := by
  let r:=δ/((e:ℝ)+1)
  have rp:0<r:=div_pos pos (by positivity)
  let h:=Real.log 2*r
  have hp:0<h:=mul_pos (Real.log_pos (by norm_num)) rp
  let A:=h⁻¹+4
  have ap:0<A:=by dsimp [A];positivity
  refine ⟨A^e,pow_pos ap _,?_⟩;intro s sp
  have one:(1:ℝ)≤s:=by exact_mod_cast sp
  let m:=s.log2
  let P:ℝ:=(s:ℝ)^r
  have pow_:((2:ℝ)^m)≤s:=by exact_mod_cast (show 2^s.log2≤s by rw [Nat.log2_eq_log_two];exact Nat.pow_log_le_self _ sp.ne')
  have grow:=Real.rpow_le_rpow (by positivity) pow_ rp.le
  rw [Real.rpow_def_of_pos (pow_pos (by norm_num) _),Real.log_pow] at grow
  have exp_:h*(m:ℝ)≤P:=by
    change Real.exp ((m:ℝ)*Real.log 2*r)≤P at grow
    have v:=Real.add_one_le_exp ((m:ℝ)*Real.log 2*r)
    dsimp only [h];nlinarith only [v,grow]
  have inv_:(m:ℝ)≤h⁻¹*P:=by
    calc
      _=h⁻¹*(h*m):=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left exp_ (inv_nonneg.mpr hp.le)
  have big:1≤P:=Real.one_le_rpow one rp.le
  have linear:(m:ℝ)+4≤A*P:=by dsimp only [A];nlinarith only [inv_,big]
  have power:=pow_le_pow_left₀ (by positivity) linear e
  rw [mul_pow] at power
  have small:r*e≤δ:=by
    have rest:r*((e:ℝ)+1)=δ:=by dsimp [r];field_simp
    nlinarith only [rp,rest]
  have remain:P^e≤(s:ℝ)^δ:=by
    rw [show P^e=(s:ℝ)^(r*e) from by dsimp [P];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg s)]]
    exact Real.rpow_le_rpow_of_exponent_le one small
  exact power.trans (mul_le_mul_of_nonneg_left remain (pow_nonneg ap.le _))

theorem original_size (p:Origin) :
    p.source.length+1≤(16*(Work.sourceSize p.n p.c.gates)^2)*(p.s.log2+4) := by
  let P:=Work.sourceSize p.n p.c.gates
  have gp:p.c.gates≤P:=by dsimp [P,Work.sourceSize];omega
  have wp:p.n≤P:=by dsimp [P,Work.sourceSize];omega
  have bp:Code.width p.n p.c.gates≤P:=by
    have bound:=Nat.log2_le_self (p.n+p.c.gates+2)
    dsimp [P,Code.width,Work.sourceSize];omega
  have one:1≤P:=by dsimp [P,Work.sourceSize];omega
  have square:P≤P^2:=by simpa [pow_two] using Nat.le_mul_self P
  have term:=Nat.mul_le_mul gp (show 6+2*Code.width p.n p.c.gates≤6+2*P by omega)
  have input:(ExplicitFile.word p.c).length=p.n+1+(p.c.gates*(6+2*Code.width p.n p.c.gates)+4*Code.width p.n p.c.gates+1):=by
    simp [ExplicitFile.word,ResidueSegments.unary_length,Code.size,add_assoc]
  have src:p.source.length+1=2*(ExplicitFile.word p.c).length+p.s.log2+3:=by
    simp [Origin.source,NativeDfsLeaf.Product.pair_size,Code.field_length,Fields.width];omega
  have cap_:p.s.log2≤P^2*p.s.log2:=Nat.le_mul_of_pos_left _ (by positivity)
  rw [src,input];change _≤16*P^2*(p.s.log2+4)
  nlinarith only [one,wp,bp,term,square,cap_]

theorem short_bins (α:ℝ) (pos:0<α) :
    ∃t:ℕ,0<t ∧ ∃F:ℝ,0<F ∧ ∃d:ℕ,∀p:Origin,0<p.s →
      (2^(p.B t):ℝ)≤F*(p.s:ℝ)^(1+α)*(Work.sourceSize p.n p.c.gates:ℝ)^d := by
  obtain ⟨t,tp,trade⟩:=choose_exponent α pos
  let A:ℝ:=(8:ℝ)^(1+α)
  refine ⟨t,tp,(Work.seedConst t:ℝ)*A,by dsimp [A,Work.seedConst];positivity,Work.exponent t,?_⟩;intro p sp
  have kp:0<p.k:=lt_min sp (Nat.two_pow_pos _)
  have bins_:=bin_rate α t 128 p.v p.k tp trade kp (min_le_right ..)
  have num:(2^(p.B t):ℝ)=(bins t 128 p.v p.k:ℝ):=by
    rw [Origin.B,p.degree_eq];simp only [bins,Nat.cast_pow,Nat.cast_ofNat];rw [Nat.mul_comm (p.m t)];rfl
  have vlim:p.v≤p.n+1:=(prepared (predicate p.c)).2.2.1
  have seeds:(q t 128 p.v:ℝ)≤(Work.seedConst t:ℝ)*(Work.sourceSize p.n p.c.gates:ℝ)^Work.exponent t:=by
    exact_mod_cast Work.source_seed t p.n p.c.gates p.v vlim
  rw [Real.mul_rpow (by norm_num) (by positivity)] at bins_
  have capso:(p.k:ℝ)^(1+α)≤(p.s:ℝ)^(1+α):=Real.rpow_le_rpow (by positivity) (by exact_mod_cast (min_le_left p.s (2^p.v))) (by positivity)
  rw [num];apply bins_.trans
  change _≤(Work.seedConst t:ℝ)*A*(p.s:ℝ)^(1+α)*(Work.sourceSize p.n p.c.gates:ℝ)^Work.exponent t
  have aa:0<A:=Real.rpow_pos_of_pos (by norm_num) _
  exact (mul_le_mul seeds (mul_le_mul_of_nonneg_left capso aa.le)
    (mul_nonneg aa.le (Real.rpow_nonneg (by positivity) _))
    (by positivity)).trans_eq (by ring)

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.cap_growth
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.short_bins

