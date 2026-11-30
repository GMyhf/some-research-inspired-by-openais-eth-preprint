import Paper7.NormalBarrierModulusPhysicalClassifier
import Paper7.NativeDfsLeafMaskFile

/-! The on-tape divisor test uses the low coefficients in increasing
binary order. The first irreducible candidate found stays on the
answer tape. An empty file is a free sentinel at every positive degree. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeDfsControl.Files NativeDfsLeaf.MaskFile
def bad (k i:ℕ):Bool:=across (digits k i) (k/2) (2^(k/2))
def hit (k:ℕ):ℕ→Option ℕ
  | 0=>none
  | j+1=>(hit k j).or (if bad k j then none else some j)
def best (k j:ℕ):Word:=((hit k j).map (mask k)).getD []
theorem packed_bits (k i:ℕ):RawTape.bits (digits k i)=mask k i:=by
  rw [RawTape.bits,mask,NativeBinary.low_digits]
  exact congrArg List.ofFn (funext (digits_bit k i))
theorem hit_spec (k j:ℕ):match hit k j with
    | none=>∀i<j,bad k i=true
    | some b=>b<j ∧ bad k b=false ∧ ∀i<b,bad k i=true:=by
  induction j with
  | zero=>change ∀i<0,_;omega
  | succ j ih=>
    unfold hit
    cases old:hit k j with
    | some b=>
      rw [old] at ih
      exact ⟨by omega,ih.2.1,ih.2.2⟩
    | none=>
      rw [old] at ih
      cases found:bad k j with
      | false=>exact ⟨Nat.lt_succ_self _,found,ih⟩
      | true=>
        intro i hi;by_cases eq:i=j
        · exact eq.symm ▸ found
        · exact ih i (by omega)
theorem best_size (k j:ℕ):(best k j).length≤k:=by
  unfold best;cases hit k j <;>simp [size]
theorem best_succ (k j:ℕ) (hk:0<k):best k (j+1)=
    if (best k j).length=0 then (if bad k j then best k j else mask k j) else best k j:=by
  unfold best
  rw [show hit k (j+1)=(hit k j).or (if bad k j then none else some j) from rfl]
  cases e:hit k j with
  | none=>cases bad k j <;>rfl
  | some i=>simp [size,Nat.ne_of_gt hk]
theorem first_modulus (k:ℕ) (positive:0<k):∃i<2^k,
    best k (2^k)=mask k i ∧ Irreducible (divisor (digits k i)) ∧
    ∀j, j < i → ¬Irreducible (divisor (digits k j)):=by
  have property:=hit_spec k (2^k)
  cases found:hit k (2^k) with
  | none=>
    rw [found] at property
    obtain ⟨v,irr⟩:=exists_modulus k positive
    obtain ⟨i,lt,word_⟩:=cover (le_refl k) v
    have b:=property i lt
    have c:bad k i=false:=(none_iff (digits k i) positive).mpr (word_.symm ▸ irr)
    rw [c] at b;contradiction
  | some i=>
    rw [found] at property
    refine ⟨i,property.1,by simp [best,found],(none_iff _ positive).mp property.2.1,?_⟩
    intro j lt irr
    have no:bad k j=false:=(none_iff _ positive).mpr irr
    have yes_:=property.2.2 j lt
    rw [no] at yes_;contradiction
end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.first_modulus

