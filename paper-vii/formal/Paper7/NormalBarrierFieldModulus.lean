import Paper7.NormalBarrierModulusPhysicalOriginal
import Paper7.NormalBarrierSamplingEncoding
import Paper7.QuadraticVerifierSelectedIndex
import Paper7.AlgebraPermissionCoordinateUnramified

/-! The defining field polynomial is the first monic irreducible found
by the real candidate/divisor scan. Its integer coefficients, odd-local
lift, complete binary coordinate chart and sampling encoding all refer
to that same printed word. -/
noncomputable section
namespace Paper7.NormalBarrier.FieldModulus
open Polynomial QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis
open BinaryModulus BinaryModulus.Physical.ModulusScan BinaryModulus.Physical.ModulusScan.Search
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile
open scoped Polynomial BigOperators

def index (n : ℕ) : ℕ := Classical.choose (first_modulus (n+1) (Nat.succ_pos _))
def coefficients (n : ℕ) : Row (n+1) := digits (n+1) (index n)
def file (n : ℕ) : Word := mask (n+1) (index n)

theorem properties (n : ℕ) :
    index n < 2^(n+1) ∧ best (n+1) (2^(n+1))=file n ∧ Irreducible (divisor (coefficients n)) ∧
      ∀ j : ℕ, j < index n → ¬Irreducible (divisor (digits (n+1) j)) :=
  Classical.choose_spec (first_modulus (n+1) (Nat.succ_pos _))

theorem unique (n i : ℕ) (hi : Irreducible (divisor (digits (n+1) i)))
    (least : ∀ j : ℕ, j < i → ¬Irreducible (divisor (digits (n+1) j))) : i=index n := by
  have p:=properties n
  apply Nat.le_antisymm
  · by_contra! h;exact least (index n) h p.2.2.1
  · by_contra! h;exact p.2.2.2 i h hi

theorem actual_scan : ∃D : Decider,∃o : Fin D.k,∃A e : ℕ,∀n,
    let P:=A*(n+2)^e
    ∃u≤2^(n+1+(n+1)/2)*P,
      FileCall.Returns D o (Fields.word (tally (n+1))) (Fields.word (file n)) u P := by
  obtain ⟨D,o,A,e,scan⟩:=BinaryModulus.Physical.ModulusScan.Search.original
  refine ⟨D,o,A,e,?_⟩;intro n
  obtain ⟨i,_,irr,least,u,bound,done_⟩:=scan (n+1) (Nat.succ_pos _)
  have equal:=unique n i irr least
  rw [equal,packed_bits] at done_
  exact ⟨u,bound,done_⟩

def integral (n : ℕ) : ℤ[X] := Polynomial.X^(n+1)+∑i:Fin (n+1),Polynomial.C ((entry (coefficients n) i).val:ℤ)*Polynomial.X^i.val
def lifted (n : ℕ) : TruncatedProbeMenu.Base[X] :=
  Polynomial.X^(n+1)+∑i:Fin (n+1),Polynomial.C ((entry (coefficients n) i).val:TruncatedProbeMenu.Base)*Polynomial.X^i.val

theorem integral_monic (n : ℕ) : (integral n).Monic := monic_X_pow_add (degree_sum_fin_lt _)
theorem lifted_monic (n : ℕ) : (lifted n).Monic := monic_X_pow_add (degree_sum_fin_lt _)

theorem degree (n : ℕ) : (lifted n).natDegree=n+1 := by
  have less:(∑i:Fin (n+1),Polynomial.C ((entry (coefficients n) i).val:TruncatedProbeMenu.Base)*Polynomial.X^i.val).degree <
      (Polynomial.X^(n+1):TruncatedProbeMenu.Base[X]).degree := by
    rw [degree_X_pow];exact degree_sum_fin_lt _
  rw [lifted,natDegree_add_eq_left_of_degree_lt less,natDegree_X_pow]

theorem integer_lift (n : ℕ) : (integral n).map (Int.castRingHom TruncatedProbeMenu.Base)=lifted n := by
  simp only [integral,lifted,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  simp only [map_natCast]

theorem reduction (n : ℕ) : (lifted n).map PermissionCoordinateUnramified.red=divisor (coefficients n) := by
  simp only [lifted,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
    Polynomial.map_mul,Polynomial.map_C]
  simp only [map_natCast,ZMod.natCast_zmod_val,divisor,polyWord,fromFn,C_mul_X_pow_eq_monomial]

theorem irreducible (n : ℕ) : Irreducible ((lifted n).map PermissionCoordinateUnramified.red) := by
  rw [reduction];exact (properties n).2.2.1

theorem binary_coefficients (n : ℕ) (i : Fin (n+1)) : (entry (coefficients n) i).val≤1 := by
  have h:=ZMod.val_lt (entry (coefficients n) i)
  change _<2 at h;omega

abbrev K (n : ℕ) := AdjoinRoot (divisor (coefficients n))
instance irreducibleFact (n : ℕ) : Fact (Irreducible (divisor (coefficients n))) := ⟨(properties n).2.2.1⟩
instance finiteField (n : ℕ) : Fintype (K n) := Fintype.ofEquiv _ (chart (coefficients n)).toEquiv

def encoding (n : ℕ) : Sampling.Encoding (K n) where
  e:=n+1
  chart:=(Equiv.piCongrRight (fun _ : Fin (n+1)=>SelectedIndex.bitEquiv)).trans (chart (coefficients n)).toEquiv
  zero:=by
    change chart (coefficients n) (fun _=>GateRows.bit false)=0
    change chart (coefficients n) 0=0
    exact map_zero _

theorem cardinality (n : ℕ) : Fintype.card (K n)=2^(n+1) := by
  rw [←Fintype.card_congr (encoding n).chart];simp [encoding]

end Paper7.NormalBarrier.FieldModulus
#print axioms Paper7.NormalBarrier.FieldModulus.actual_scan
#print axioms Paper7.NormalBarrier.FieldModulus.irreducible
#print axioms Paper7.NormalBarrier.FieldModulus.cardinality
