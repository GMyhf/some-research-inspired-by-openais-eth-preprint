import Paper7.NormalBarrierBinaryModulusProbe
import Paper7.NormalBarrierQuotientBound

/-! End-to-end hidden quotient recovery without a finite-field operation
oracle. The register modulus is found by executable trial division and
all requested field coordinates are produced by binary arithmetic. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis TraceSlices StatePath
open scoped BigOperators

def candidates (m : Row (d+1)) (C : X w → Bool) := choose
  (fun b => acquire (C ∘ bitMap m b w)) (List.ofFn (order (d+1)))

theorem candidates_cost (m : Row (d+1)) (C : X w → Bool) :
    (candidates m C).calls=(2^(d+1))^2 ∧ (candidates m C).adds=2^(d+1)*((d+1)*2^(d+1)) ∧
    (candidates m C).rowBits≤2^(d+1)*(2^(d+1)*((d+1)*(1+3*(d+1))+(d+1))) := by
  obtain ⟨q,add,row⟩ := choose_cost (fun b => C ∘ bitMap m b w) (List.ofFn (order (d+1)))
  conv at q => rhs; rw [List.length_ofFn,card_cube]
  conv at add => rhs; rw [List.length_ofFn,card_cube]
  conv at row => rhs; rw [List.length_ofFn,card_cube]
  exact ⟨q.trans (sq _).symm,add,row⟩

theorem candidates_winner (m : Row (d+1)) (C : X w → Bool) (irr : Irreducible (divisor m))
    (hw : 0<w) (room : (2^(dimension C)-1)*(w-1)<2^(d+1)) :
    ∃b data,(candidates m C).best=some (b,data) ∧ data=acquire (C ∘ bitMap m b w) ∧
      Function.Surjective (signature C (bitMap m b w)) := by
  let make := fun b => acquire (C ∘ bitMap m b w)
  let bs := List.ofFn (order (d+1))
  have property := choose_spec make bs
  obtain ⟨g,onto⟩ := good_parameter m irr C hw room
  have mem : g∈bs := List.mem_ofFn.mpr ((order _).surjective g)
  cases hp : (choose make bs).best with
  | none =>
    have eq : bs=[] := by rwa [hp] at property
    rw [eq] at mem
    contradiction
  | some pair =>
    obtain ⟨b,data⟩ := pair
    rw [hp] at property
    obtain ⟨eq,_,highest⟩ := property
    have cmp := highest g mem
    rw [eq] at cmp
    change (acquire (C ∘ bitMap m g w)).basis.length≤(acquire (C ∘ bitMap m b w)).basis.length at cmp
    rw [(acquire_exact _).2.2.1,(acquire_exact _).2.2.1,(score_full C _).mpr onto] at cmp
    exact ⟨b,data,hp,eq,(score_full C _).mp (le_antisymm (score_cap ..) cmp)⟩

def raw (m : Row (d+1)) (C : X w → Bool) : Output w × ℕ :=
  let s := candidates m C
  match s.best with
  | none => (defaultOutput w,s.calls)
  | some (b,data) =>
    let v := columns C (bitMap m b w)
    (materialize data v,s.calls+∑i : Fin w,(v[i.val]'i.isLt).2)

theorem raw_exact (m : Row (d+1)) (C : X w → Bool) (irr : Irreducible (divisor m))
    (hw : 0<w) (room : (2^(dimension C)-1)*(w-1)<2^(d+1)) :
    let out := (raw m C).1
    out.rank=dimension C ∧ Function.Surjective (outputMap out) ∧ (∀x,outputBit out x=C x) ∧
      (raw m C).2≤(1+2*w)*(2^(d+1))^2 := by
  obtain ⟨b,data,found,eq,onto⟩ := candidates_winner m C irr hw room
  let shifts := columns C (bitMap m b w)
  have output : (raw m C).1=materialize (acquire (C ∘ bitMap m b w)) shifts := by
    dsimp only [raw]; rw [found,eq]
  obtain ⟨dim,surj,correct⟩ := materialize_exact C _ onto
  dsimp only
  rw [output]
  refine ⟨dim,surj,correct,?_⟩
  dsimp only [raw]
  rw [found,(candidates_cost m C).1]
  dsimp only
  have cost := column_cost C _ onto
  nlinarith only [cost]

def uniform (r : ℕ) (C : X w → Bool) : Output w × ℕ :=
  if w=0 then (constantOut w (C 0),1) else
    let k := degree (fieldParameter w r)
    raw (selected (k-1+1)) C

theorem uniform_exact (r : ℕ) (C : X w → Bool) (promised : dimension C≤r) :
    let answer := uniform r C
    answer.1.rank=dimension C ∧ Function.Surjective (outputMap answer.1) ∧
    (∀x,outputBit answer.1 x=C x) ∧ answer.2≤(1+2*w)*16*(fieldParameter w r+1)^2 := by
  by_cases vanish : w=0
  · subst w
    have one : uniform r C=(constantOut 0 (C 0),1) := by rfl
    dsimp only
    rw [one]
    have dim : dimension C=0 := Nat.eq_zero_of_le_zero (smallest C LinearMap.id C rfl)
    refine ⟨dim.symm,fun _ => ⟨0,funext (fun i => Fin.elim0 i)⟩,?_,?_⟩
    · intro x; rw [constant_value]; exact congrArg C (funext (fun i => Fin.elim0 i))
    · norm_num [fieldParameter]
  · let u := fieldParameter w r
    let k := degree u
    have width : k-1+1=k := Nat.sub_add_cancel (degree_pos u)
    have cap : (2^(dimension C)-1)*(w-1)≤u :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) promised) 1)
    have room : (2^(dimension C)-1)*(w-1)<2^(k-1+1) := by
      rw [width]; have fine := room_for_weights u
      change 2*u+1≤2^k at fine
      omega
    have exactness := raw_exact (selected (k-1+1)) C (selected_irreducible _ (Nat.zero_lt_succ _)) (Nat.pos_of_ne_zero vanish) room
    have out : uniform r C=raw (selected (k-1+1)) C := if_neg vanish
    dsimp only
    rw [out]
    refine ⟨exactness.1,exactness.2.1,exactness.2.2.1,exactness.2.2.2.trans ?_⟩
    rw [width]
    have price := Nat.pow_le_pow_left (field_candidate_space u) 2
    calc
      _ ≤ (1+2*w)*(4*(u+1))^2 := Nat.mul_le_mul_left _ price
      _ = _ := by dsimp only [u]; ring

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.uniform_exact
