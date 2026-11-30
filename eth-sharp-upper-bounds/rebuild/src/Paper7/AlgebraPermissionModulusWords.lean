import Paper7.NormalBarrierBinaryModulusSearch
import Paper7.QuadraticVerifierRankTapeSubstitution
import Paper7.WordSimulationPrimitives

/-! All binary polynomials of degree below a variable e occur among
the actual e-bit integer masks. The same mask supplies the lower
coefficients of a monic candidate of degree exactly e. -/
namespace Paper7.PermissionModulusWords
open QuadraticVerifier NormalBarrier.QuotientRecovery.BinaryBasis NormalBarrier.BinaryModulus Polynomial
  QuadraticVerifier.RankReduction.Tape
open scoped Polynomial
def scalar (b:Bool):F:=if b then 1 else 0
theorem scalar_bit (u:F):scalar (bit u)=u:=by rcases field_zero_or_one u with rfl|rfl <;> decide
theorem bit_scalar (u:Bool):bit (scalar u)=u:=by cases u <;> decide
theorem bit_injective:Function.Injective bit:=fun a b eq=>(scalar_bit a).symm.trans ((congrArg scalar eq).trans (scalar_bit b))
def mask (e a:ℕ):Fin e→F:=fun i=>scalar (a.testBit i.val)
noncomputable def plain (e a:ℕ):P:=fromFn e (mask e a)
noncomputable def monic (e a:ℕ):P:=divisor (packed (mask e a))
theorem monic_eq (e a:ℕ):monic e a=Polynomial.X^e+plain e a:=by
  unfold monic divisor polyWord plain;congr 2;funext i;exact entry_packed _ _
theorem monic_degree (e a:ℕ):(monic e a).natDegree=e:=divisor_degree _
theorem monic_monic (e a:ℕ):(monic e a).Monic:=divisor_monic _
theorem coeff (e a i:ℕ):(plain e a).coeff i=if i<e then scalar (a.testBit i) else 0:=by
  unfold plain;split_ifs with h
  · exact fromFn_coeff_low _ h
  · exact fromFn_coeff_high _ (by omega)
theorem bit_coeff (e a i:ℕ):bit ((plain e a).coeff i)=(if i<e then a.testBit i else false):=by
  rw [coeff];split_ifs <;> first | exact bit_scalar _ | decide
theorem represented (u:Fin e→F):∃a,a<2^e ∧ mask e a=u:=by
  let b:=fun i=>bit (u i);let v:=WordSimulation.bitWord b
  refine ⟨v.toNat,v.isLt,?_⟩;funext i
  have eq:v.toNat.testBit i.val=b i:=WordSimulation.bitWord_digit b i
  change scalar (v.toNat.testBit i.val)=u i;rw [eq];exact scalar_bit _
theorem all_low (e:ℕ) (g:P) (h:g.natDegree<e):∃a,a<2^e ∧ plain e a=g:=by
  obtain ⟨a,ha,eq⟩:=represented (fun i:Fin e=>g.coeff i.val)
  refine ⟨a,ha,?_⟩;ext i
  by_cases inside:i<e
  · exact (fromFn_coeff_low _ inside).trans (congrFun eq ⟨i,inside⟩)
  · exact (fromFn_coeff_high _ (Nat.le_of_not_gt inside)).trans (coeff_eq_zero_of_natDegree_lt (by omega)).symm
theorem has_degree (e a:ℕ):0<(plain e a).natDegree ↔ ∃ i : ℕ, i < e ∧ 0 < i ∧ a.testBit i = true:=by
  constructor
  · intro pos
    let g:=plain e a;have nz:g≠0:=by intro zero;rw [show plain e a=0 from zero,natDegree_zero] at pos;omega
    have bound:g.natDegree<e:=(natDegree_lt_iff_degree_lt nz).mpr (fromFn_degree_lt _)
    refine ⟨g.natDegree,bound,pos,?_⟩
    have good:g.coeff g.natDegree≠0:=leadingCoeff_ne_zero.mpr nz
    have b:bit (g.coeff g.natDegree)=true:=by rw [(field_zero_or_one _).resolve_left good];decide
    rw [show bit (g.coeff g.natDegree)=_ from bit_coeff e a g.natDegree,if_pos bound] at b;exact b
  · rintro ⟨i,hi,pos,yes⟩
    apply pos.trans_le;apply le_natDegree_of_ne_zero
    rw [coeff,if_pos hi,yes];decide
theorem exists_monic (e:ℕ) (pos:0<e):∃a,a<2^e ∧ Irreducible (monic e a):=by
  obtain ⟨v,h⟩:=exists_modulus e pos
  obtain ⟨a,ha,eq⟩:=represented v
  exact ⟨a,ha,by simpa only [monic,eq] using h⟩

#print axioms represented
#print axioms has_degree
#print axioms exists_monic
end Paper7.PermissionModulusWords
