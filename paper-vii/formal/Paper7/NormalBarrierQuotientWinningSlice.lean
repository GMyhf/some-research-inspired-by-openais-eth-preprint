import Paper7.NormalBarrierQuotientWalshSliceScore
import Paper7.NormalBarrierQuotientSlices

/-! The streaming record retains only the least period-score file and its
field index. Its selected slice maps onto the minimum quotient. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice
open QuadraticVerifier BinaryModulus.Physical BinaryModulus.Physical.Voting TraceSlices
open SliceScore NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

structure Record where
  index : ℕ
  data : Word
def initial (a : Archive) : Record := ⟨0,tally (2*degree a+4)⟩
def best (a : Archive) : ℕ→Record
  | 0 => initial a
  | j+1 => if (SliceScore.score a j).length<(best a j).data.length then ⟨j,SliceScore.score a j⟩ else best a j

theorem paid (a : Archive) (j : ℕ) : (best a j).data.length≤2*degree a+4 := by
  induction j with
  | zero => exact (List.length_replicate ..).le
  | succ j ih => rw [best];split
                 · have := score_size a j;dsimp only;omega
                 · exact ih

theorem least (a : Archive) (j : ℕ) (hj : 0<j) :
    (best a j).index<j ∧ (best a j).data=SliceScore.score a (best a j).index ∧
    ∀i<j,(best a j).data.length≤(SliceScore.score a i).length := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases atZero : j=0
    · subst j
      have seed : (best a 0).data.length=2*degree a+4 := List.length_replicate
      have start : (SliceScore.score a 0).length<(best a 0).data.length := by have := score_size a 0;omega
      rw [best,if_pos start]
      refine ⟨Nat.zero_lt_one,rfl,?_⟩
      intro i hi
      have e : i=0 := by omega
      subst i;exact le_rfl
    · obtain ⟨old,value,valid⟩ := ih (by omega)
      rw [best];split
      · rename_i shorter
        refine ⟨Nat.lt_succ_self _,rfl,?_⟩
        intro i hi
        by_cases eq_ : i=j
        · subst i;rfl
        · exact shorter.le.trans (valid i (by omega))
      · rename_i keep
        refine ⟨by omega,value,?_⟩
        intro i hi
        by_cases eq_ : i=j
        · subst i;omega
        · exact valid i (by omega)

def Q_ (a : Archive) := 2^degree a
def winner (a : Archive) := (best a (Q_ a)).index
theorem maximal (a : Archive) (i : ℕ) (hi : i<Q_ a) : rank a i≤rank a (winner a) := by
  obtain ⟨_,data,lower⟩ := least a (Q_ a) (Nat.two_pow_pos _)
  have shorter := lower i hi
  rw [data,SliceScore.size,SliceScore.size] at shorter
  have cap := rank_le a i
  have cap' := rank_le a (winner a)
  change 2*(degree a-rank a (winner a)+1)+1≤2*(degree a-rank a i+1)+1 at shorter
  omega

def linear (a : Archive) (j : ℕ) : X (degree a) →ₗ[F] X a.p.w :=
  slice (FieldOrder.K a.p) (Coordinates.chart_ a.p) (FieldOrder.element a.p j)
theorem onto (a : Archive) (positive : 0<a.p.w)
    (room : (2^(dimension (FieldOrder.predicate a.p))-1)*(a.p.w-1)<Q_ a) :
    Function.Surjective (signature (FieldOrder.predicate a.p) (linear a (winner a))) := by
  let p := a.p
  let K := FieldOrder.K p
  let C := FieldOrder.predicate p
  let A := Coordinates.chart_ p
  letI : Fintype K := Fintype.ofEquiv (X (k p)) (BinaryModulus.chart p.m).toEquiv
  have fieldCard : Fintype.card K=Q_ a := FieldOrder.card p
  have room' : (2^(dimension C)-1)*(p.w-1)<Fintype.card K := fieldCard.symm ▸ room
  let z := winning K A (FieldOrder.ordering p) C
  have full := winning_onto K A (FieldOrder.ordering p) C positive room'
  have bestRank : dimension (C ∘ slice K A z)=dimension C := (score_full ..).mpr full
  obtain ⟨j,hj⟩ := (FieldOrder.ordering p).surjective z
  have idx : j.val<Q_ a := j.isLt.trans_eq fieldCard
  have exact_ : rank a j.val=dimension C := by
    change dimension (C ∘ slice K A (FieldOrder.element p j.val))=dimension C
    rw [←FieldOrder.numbered p j,hj];exact bestRank
  apply (score_full ..).mp
  exact le_antisymm (score_cap ..) (exact_ ▸ maximal a j.val idx)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice.maximal
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice.onto
