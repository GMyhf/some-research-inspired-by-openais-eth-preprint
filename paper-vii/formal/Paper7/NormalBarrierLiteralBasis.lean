import Paper7.NormalBarrierFieldModulus
import Paper7.NormalBarrierBinaryTrial

/-! The binary state indices name the literal powers 1,U,...,U^(e-1)
of the single printed irreducible polynomial, not an unspecified or
rescaled finite-field basis. -/
noncomputable section
namespace Paper7.NormalBarrier.LiteralBasis
open Polynomial QuadraticVerifier QuotientRecovery.BinaryBasis BinaryModulus Module
open scoped BigOperators Polynomial Classical

def basis (n : ℕ) : Basis (Fin (n+1)) F (FieldModulus.K n) :=
  Basis.ofEquivFun (chart (FieldModulus.coefficients n)).symm

theorem coordinates (n : ℕ) (x : FieldModulus.K n) (i : Fin (n+1)) :
    (basis n).repr x i=(chart (FieldModulus.coefficients n)).symm x i := rfl

theorem power (n : ℕ) (i : Fin (n+1)) :
    basis n i=AdjoinRoot.root (divisor (FieldModulus.coefficients n))^i.val := by
  rw [basis,Basis.coe_ofEquivFun]
  change AdjoinRoot.mk _ (∑j : Fin (n+1),monomial j.val (Pi.single i (1:F) j))=_
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,monomial_one_right_eq_X_pow,map_pow,AdjoinRoot.mk_X]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,monomial_zero_right]
  · simp

theorem unit (n : ℕ) : basis n ⟨0,Nat.succ_pos _⟩=1 := by rw [power,pow_zero]

def n (w : ℕ) : ℕ:=StatePath.degree w-1
theorem width (w : ℕ) : n w+1=StatePath.degree w:=Nat.sub_add_cancel (StatePath.degree_pos w)
abbrev K (w : ℕ):=FieldModulus.K (n w)
def B (w : ℕ) : Basis (Fin (StatePath.degree w)) F (K w):=
  (basis (n w)).reindex (finCongr (width w))

theorem basis_power (w : ℕ) (i : Fin (StatePath.degree w)) :
    B w i=AdjoinRoot.root (divisor (FieldModulus.coefficients (n w)))^i.val := by
  rw [B,Basis.reindex_apply,power]
  rfl

theorem basis_one (w : ℕ) : B w (StatePath.unitState w)=1 := by
  rw [basis_power]
  exact pow_zero _

theorem field_card (w : ℕ) : Fintype.card (K w)=2^(StatePath.degree w) := by
  rw [FieldModulus.cardinality,width]

theorem fair_bits (w : ℕ) :
    Fintype.card ((Fin w→K w)×(Fin (StatePath.degree w)→F))=2^((w+1)*StatePath.degree w) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,field_card,ZMod.card]
  rw [←pow_mul,←pow_add]
  congr 1
  ring

end Paper7.NormalBarrier.LiteralBasis
#print axioms Paper7.NormalBarrier.LiteralBasis.basis_power
#print axioms Paper7.NormalBarrier.LiteralBasis.fair_bits
