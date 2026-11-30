import Paper7.NormalBarrierBinaryModulusRecovery

/-! Fixed-rank recognition now uses the concrete binary-field recovery
on every circuit, including circuits outside the promise. Query costs
and the table-size bound hold even when no good slice is guaranteed. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier TraceSlices QuotientRecovery QuotientRecovery.BinaryBasis StatePath
open scoped BigOperators

theorem column_calls_any (C : X w → Bool) (T : X k →ₗ[F] X w) :
    (∑i : Fin w,((columns C T)[i.val]'i.isLt).2)≤w*(2*(2^k)^2) := by
  calc
    _ ≤ ∑_i : Fin w,2*(2^k)^2 := Finset.sum_le_sum fun i _ => by
      have h := (pick_exact C T (unit i) (List.ofFn (order k))).2
      conv at h => rhs; rw [List.length_ofFn,card_cube]
      simpa only [columns,Vector.getElem_ofFn,oneColumn] using h.trans_eq (show 2^k*(2*2^k)=2*(2^k)^2 by ring)
    _ = _ := by simp

theorem raw_any (m : Row (d+1)) (C : X w → Bool) :
    (raw m C).1.rank≤d+1 ∧ (raw m C).2≤(1+2*w)*(2^(d+1))^2 := by
  let make := fun b => acquire (C ∘ bitMap m b w)
  have pick := choose_spec make (List.ofFn (order (d+1)))
  change BestSpec _ _ (candidates m C).best at pick
  dsimp only [raw]
  cases hp : (candidates m C).best with
  | none =>
    rw [hp] at pick
    have ne : 0∈List.ofFn (order (d+1)) := List.mem_ofFn.mpr ((order _).surjective 0)
    change List.ofFn (order (d+1))=[] at pick
    rw [pick] at ne
    contradiction
  | some v =>
    obtain ⟨b,data⟩ := v
    rw [hp] at pick
    obtain ⟨eq,_,_⟩ := pick
    have ord : Ordered (make b).basis := by
      change Ordered (buildWork _).1
      rw [(buildWork_exact _).1]
      exact build_ordered _
    have first := length_le _ ord
    have price := column_calls_any C (bitMap m b w)
    change data.basis.length≤d+1 ∧ (candidates m C).calls+(∑i : Fin w,((columns C (bitMap m b w))[i.val]'i.isLt).2)≤_
    rw [eq,(candidates_cost ..).1]
    exact ⟨first,by nlinarith only [price]⟩

theorem uniform_any (r : ℕ) (C : X w → Bool) :
    (uniform r C).1.rank≤degree (fieldParameter w r) ∧
    (uniform r C).2≤16*(1+2*w)*(fieldParameter w r+1)^2 := by
  by_cases wz : w=0
  · subst w; simp [uniform,constantOut,fieldParameter]
  · let u := fieldParameter w r
    let k := degree u
    have wide : k-1+1=k := Nat.sub_add_cancel (degree_pos u)
    have e : uniform r C=raw (selected (k-1+1)) C := if_neg wz
    rw [e]
    obtain ⟨len,price⟩ := raw_any (selected (k-1+1)) C
    refine ⟨len.trans_eq wide,price.trans ?_⟩
    rw [wide]
    have bound := Nat.pow_le_pow_left (field_candidate_space u) 2
    calc
      _ ≤ (1+2*w)*(4*(u+1))^2 := Nat.mul_le_mul_left _ bound
      _ = _ := by dsimp only [u]; ring

def checkedCandidate (r : ℕ) (C : X w → Bool) : Output w :=
  let out := (uniform r C).1
  if out.rank≤r then out else defaultOutput w

def verifyViolation (r : ℕ) (C : X w → Bool) (x : X w) : Bool := outputBit (checkedCandidate r C) x != C x

theorem verify_exact (r : ℕ) (C : X w → Bool) : (∃x,verifyViolation r C x=true) ↔ r<dimension C := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra! bound
    obtain ⟨dim,_,same,_⟩ := uniform_exact r C bound
    have cap : (uniform r C).1.rank≤r := dim.le.trans bound
    have eq : checkedCandidate r C=(uniform r C).1 := if_pos cap
    simp only [verifyViolation,eq,same,bne_self_eq_false,Bool.false_eq_true] at hx
  · intro high
    by_contra! denial
    let o := checkedCandidate r C
    have cap : o.rank≤r := by
      dsimp only [o,checkedCandidate]
      split
      · assumption
      · exact Nat.zero_le _
    let g (y : X o.rank) := o.truth[((numbered o.rank).symm y).val]'((numbered o.rank).symm y).isLt
    have shape : C=g ∘ outputMap o := by
      funext x
      have h := denial x
      change C x=outputBit (checkedCandidate r C) x
      have e : (outputBit (checkedCandidate r C) x != C x)=false := Bool.eq_false_iff.mpr h
      exact (bne_eq_false_iff_eq.mp e).symm
    exact (Nat.not_lt_of_ge ((smallest C _ _ shape).trans cap)) high

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.uniform_any
#print axioms Paper7.NormalBarrier.BinaryModulus.verify_exact
