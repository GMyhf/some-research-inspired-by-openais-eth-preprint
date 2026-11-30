import Paper7.NativeRationalLocalFile
import Paper7.NativeRationalIntegerResult

noncomputable section
namespace Paper7.NativeRational
open NativeRationalLocalProgram TruncatedProbeMenu NativeCauchy
open scoped BigOperators

def originalLocal (b:ℕ) (q:ℚ):Base:=localized b q.num q.den
def originalInteger (P b:ℕ) (q:ℚ):ℤ:=(value P b q.num q.den).val

theorem original_local_image (b:ℕ) (q:ℚ) (height:q.den≤2^b):
    rationalMap (originalLocal b q)=(2:ℚ)^b*q:=by
  rw [originalLocal,localized_rational b q.num q.den q.den_pos height,Rat.num_div_den]

theorem original_integer_reduction (P b:ℕ) (q:ℚ) (height:q.den≤2^b):
    (originalInteger P b q:ZMod (2^P))=reduce P (originalLocal b q):=by
  simp only [originalInteger,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact NativeRationalLocalProgram.local_reduction P b q.num q.den q.den_pos height

theorem original_integer_height (P b:ℕ) (q:ℚ):
    (originalInteger P b q).natAbs≤2^P:=by
  change (value P b q.num q.den).val≤2^P
  exact (ZMod.val_lt _).le

theorem original_scaled_contraction {V S:Type*} [Fintype V] [Fintype S]
    (b:V→ℕ) (q:V→S→ℚ) (height:∀v s,(q v s).den≤2^(b v)):
    rationalMap (localizedContraction (fun v s=>originalLocal (b v) (q v s)))=
      (2:ℚ)^(∑v,b v)*rationalContraction q:=by
  classical
  simp only [localizedContraction,rationalContraction,map_sum,map_prod,
    original_local_image _ _ (height _ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]

theorem original_contraction_residue {V S:Type*} [Fintype V] [Fintype S]
    (P:ℕ) (b:V→ℕ) (q:V→S→ℚ) (height:∀v s,(q v s).den≤2^(b v)):
    ((∑s,∏v,originalInteger P (b v) (q v s):ℤ):ZMod (2^P))=
      reduce P (localizedContraction (fun v s=>originalLocal (b v) (q v s))):=
  integer_reduction P _ _ (fun v s=>original_integer_reduction P (b v) (q v s) (height v s))

theorem original_temporary_height (P:ℕ) (b:Fin v→ℕ) (q:Fin v→(Fin M→Bool)→ℚ):
    (NativeIntegerMonomial.contraction (fun i σ=>originalInteger P (b i) (q i σ))).natAbs≤2^(M+v*P):=
  temporary_integer_height _ P (fun i σ=>original_integer_height P (b i) (q i σ))

end Paper7.NativeRational
#print axioms Paper7.NativeRational.original_scaled_contraction
#print axioms Paper7.NativeRational.original_contraction_residue
