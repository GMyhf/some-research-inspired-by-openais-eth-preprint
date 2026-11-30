import Paper7.NormalBarrierQuotientOutput
import Paper7.NormalBarrierProbeBudget

/-! The caller supplies only a rank cap and the predicate. The same
size schedule as the counting algorithm fixes the extension field.
Truncating an unpromised result gives a single-original-input
certificate for failure of the fixed-rank promise. -/

noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices StatePath
open scoped BigOperators

variable (K : Type) [Field K] [Fintype K] [Algebra F K]

def measuredRecovery (A : X k ≃ₗ[F] K) (C : X w → Bool) : Output w × ℕ :=
  let s := chooseSlices K A C
  match s.best with
  | none => (defaultOutput w,s.calls)
  | some (b,data) =>
    let v := columns C (slice K A b)
    (materialize data v,s.calls+∑i : Fin w,(v[i.val]'i.isLt).2)

theorem recovery_calls (A : X k ≃ₗ[F] K) (C : X w → Bool) (hw : 0<w)
    (field : (2^(dimension C)-1)*(w-1)<Fintype.card K) :
    (measuredRecovery K A C).1=recover K A C ∧ (measuredRecovery K A C).2≤(1+2*w)*(2^k)^2 := by
  obtain ⟨b,data,found,_,onto⟩ := chooseSlices_winner K A C hw field
  simp only [measuredRecovery,recover,found,(chooseSlices_cost K A C).1]
  refine ⟨trivial,?_⟩
  have le := column_cost C (slice K A b) onto
  nlinarith only [le]

def constantOut (w : ℕ) (b : Bool) : Output w := ⟨0,Vector.replicate w (BinaryBasis.packed 0),Vector.replicate 1 b⟩

theorem constant_value (b : Bool) (x : X w) : outputBit (constantOut w b) x=b := by
  simp [outputBit,constantOut]

def fieldParameter (w r : ℕ) := (2^r-1)*(w-1)

local instance (u : ℕ) : Fintype (Extension u) := Fintype.ofFinite _

def withBound (r : ℕ) (C : X w → Bool) : Output w :=
  if w=0 then constantOut w (C 0) else
    let u := fieldParameter w r
    recover (Extension u) (standard u).equivFun.symm C

theorem parameter_room (C : X w → Bool) (cap : dimension C≤r) :
    (2^(dimension C)-1)*(w-1)<Fintype.card (Extension (fieldParameter w r)) := by
  have mono := Nat.mul_le_mul_right (w-1) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) cap) 1)
  have large := (precision (fieldParameter w r)).1
  change (2^dimension C-1)*(w-1)≤fieldParameter w r at mono
  omega

theorem bounded_exact (r : ℕ) (C : X w → Bool) (cap : dimension C≤r) :
    (withBound r C).rank=dimension C ∧ Function.Surjective (outputMap (withBound r C)) ∧
      ∀x,outputBit (withBound r C) x=C x := by
  by_cases wz : w=0
  · subst w
    have dim : dimension C=0 := Nat.eq_zero_of_le_zero (smallest C LinearMap.id C rfl)
    refine ⟨by simp [withBound,constantOut,dim],?_,?_⟩
    · intro y; exact ⟨0,funext (fun i => Fin.elim0 i)⟩
    · intro x; rw [withBound,if_pos rfl,constant_value]; exact congrArg C (funext (fun i => Fin.elim0 i))
  · have hw : 0<w := Nat.pos_of_ne_zero wz
    have correct := recover_exact (Extension (fieldParameter w r)) (standard _).equivFun.symm C hw (parameter_room C cap)
    have e : withBound r C=recover (Extension (fieldParameter w r)) (standard _).equivFun.symm C := if_neg wz
    rw [e]
    exact ⟨correct.1,correct.2.1,correct.2.2.1⟩

def candidate (r : ℕ) (C : X w → Bool) : Output w :=
  let o := withBound r C
  if o.rank≤r then o else defaultOutput w

theorem candidate_cap (r : ℕ) (C : X w → Bool) : (candidate r C).rank≤r := by
  dsimp only [candidate]
  split
  · assumption
  · exact Nat.zero_le _

theorem high_rank_iff (r : ℕ) (C : X w → Bool) :
    r<dimension C ↔ ∃x,outputBit (candidate r C) x≠C x := by
  constructor
  · intro above
    by_contra! yes
    let o := candidate r C
    let g (y : X o.rank) := o.truth[((numbered o.rank).symm y).val]'((numbered o.rank).symm y).isLt
    have shape : C=g ∘ outputMap o := funext (fun x => (yes x).symm)
    exact (Nat.not_lt_of_ge ((smallest C (outputMap o) g shape).trans (candidate_cap r C))) above
  · rintro ⟨x,bad⟩
    by_contra! cap
    obtain ⟨dim,_,eq⟩ := bounded_exact r C cap
    have ok : (withBound r C).rank≤r := dim.le.trans cap
    exact bad (by simpa only [candidate,if_pos ok] using eq x)

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.recovery_calls
#print axioms Paper7.NormalBarrier.QuotientRecovery.bounded_exact
#print axioms Paper7.NormalBarrier.QuotientRecovery.high_rank_iff
