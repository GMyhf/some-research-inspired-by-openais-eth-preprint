import Paper7.WordSimulationDivision
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Ult

/-! Width-bounded native circuit syntax. The value of each built-in instruction
has an independent word specification. Their concrete compilers can be placed
inside freely composed controllers for addressed instruction and data memory. -/

namespace Paper7.WordSimulation

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
open Arithmetic Division

namespace Extra

variable {α : Type} [Hashable α] [DecidableEq α]

theorem overflow_loop_cost (g : AIG α) (l r : AIG.RefVec g w) (i : ℕ) (carry : g.Ref) :
    (mkOverflowBit.go g l r i carry).aig.decls.size ≤ g.decls.size+6*(w-i) := by
  unfold mkOverflowBit.go
  dsimp only
  split
  next hi =>
    refine (overflow_loop_cost _ _ _ _ _).trans ?_
    have hh := carryBit_cost g ⟨l.get i hi, r.get i hi, carry⟩
    omega
  · simp
termination_by w-i

theorem overflow_cost (g : AIG α) (u : OverflowInput g) :
    (mkOverflowBit g u).aig.decls.size ≤ g.decls.size+6*u.w := by
  unfold mkOverflowBit
  apply overflow_loop_cost

theorem unsigned_cmp_cost (g : AIG α) (u : AIG.BinaryRefVec g w) :
    (BVPred.mkUlt g u).aig.decls.size ≤ g.decls.size+6*w := by
  unfold BVPred.mkUlt AIG.mkNotCached
  dsimp only
  apply (overflow_cost ..).trans
  rw [not_cost]

def compare {I : Type} (l r : Fin w → I) : Block I Unit :=
  let res := BVPred.mkUlt (declareAtoms (w+w) id).graph (RingOp.twoWords w)
  .aig res.aig (Fin.addCases l r) (fun _ => res.ref)

theorem compare_cost {I : Type} (l r : Fin w → I) : (compare l r).gates ≤ 8*w+1 := by
  have h := unsigned_cmp_cost _ (RingOp.twoWords w)
  rw [declareAtoms_size] at h
  change _ ≤ _ at h
  exact h.trans (by omega)

theorem compare_correct {I : Type} (l r : Fin w → I) (a : I → Bool) :
    (compare l r).run a () = BitVec.ult (bitWord (a ∘ l)) (bitWord (a ∘ r)) := by
  change AIG.denote (a ∘ Fin.addCases l r) (BVPred.mkUlt (declareAtoms (w+w) id).graph (RingOp.twoWords w)) = _
  apply BVPred.mkUlt_denote_eq
  · intro i hi
    simp only [RingOp.twoWords, refVector_get, declareAtoms_correct, Function.comp_apply, id_eq,
      bitWord_digit _ (⟨i, hi⟩ : Fin w), Fin.addCases_left]
  · intro i hi
    simp only [RingOp.twoWords, refVector_get, declareAtoms_correct, Function.comp_apply, id_eq,
      bitWord_digit _ (⟨i, hi⟩ : Fin w), Fin.addCases_right]

/-- Projection and canonical zero extension include the zero-width word. -/
def resize {I : Type} (src : Fin n → I) (k : ℕ) : Block I (Fin k) :=
  (Block.fork (.wire src) (.constant false)).project fun j =>
    if h : j.val < n then .inl ⟨j.val, h⟩ else .inr ()

@[simp] theorem resize_cost {I : Type} (src : Fin n → I) (k : ℕ) : (resize src k).gates = 1 := rfl

theorem resize_correct {I : Type} (src : Fin n → I) (k : ℕ) (a : I → Bool) :
    (resize src k).run a = bits ((bitWord (a ∘ src)).setWidth k) := by
  funext j
  change Sum.elim (a ∘ src) (fun _ : Unit => false)
    (if h : j.val < n then Sum.inl ⟨j.val,h⟩ else Sum.inr ()) =
      ((bitWord (a ∘ src)).setWidth k).getLsbD j.val
  rw [BitVec.getLsbD_setWidth, decide_eq_true j.isLt, Bool.true_and]
  split
  next h => exact (bitWord_digit (a ∘ src) ⟨j.val,h⟩).symm
  next h => exact (BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)).symm

/-- Total extensional division semantics. The zero-divisor error convention
clears both the validity bit and all other output fields. -/
def divisionValue (a d : Word w) : ResultPort w → Bool :=
  let s := Finset.univ.filter (fun i => d i=true)
  if h : s.Nonempty then
    let v := s.min' h
    fun
      | .valid => decide (∀ i, a (low v i) = false)
      | .loss j => decide (j=v)
      | .value j => decide (v.val+j.val<w) && (quotientValue (bitWord a) (bitWord d) v).getLsbD j
  else fun _ => false

theorem divide_total_correct {I : Type} (num den : Fin w → I) (a : I → Bool) :
    (divide num den).run a = divisionValue (a ∘ num) (a ∘ den) := by
  classical
  unfold divisionValue
  dsimp only
  split
  next h =>
    let s := Finset.univ.filter (fun i => (a ∘ den) i=true)
    let v := s.min' h
    have hv : (a ∘ den) v = true ∧ clearBelow (a ∘ den) v := by
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem s h)).2, ?_⟩
      intro i
      apply Bool.eq_false_iff.mpr
      intro ht
      have hm := Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
      change v.val ≤ i.val at hm
      omega
    obtain ⟨hvalid, hmask, hout⟩ := divide_outputs num den a v hv
    funext z
    cases z with
    | valid =>
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hvalid
    | loss j =>
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hmask j
    | value j => exact hout j
  next h =>
    have hd (i : Fin w) : a (den i) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨hv, hl⟩ := zero_divisor_rejected num den a hd
    funext z
    cases z with
    | valid => exact hv
    | loss i => exact hl i
    | value i =>
      let ext := Sum.elim a ((firstMask den).run a)
      change (andWords Sum.inl Sum.inr).run (Sum.elim ((maskBlock Sum.inr).run ext)
        ((quotientRaw (Sum.inl ∘ num) (Sum.inl ∘ den) Sum.inr).run ext)) i = false
      rw [andWords_correct]
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      suffices (maskBlock Sum.inr).run ext i = false by rw [this, Bool.false_and]
      rw [maskBlock, Block.run_vector]
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨j, hj, _⟩ := (select_correct ..).mp hh
      change (divide num den).run a (.loss j) = true at hj
      simp [hl j] at hj

end Extra

end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.Extra.compare_cost
#print axioms Paper7.WordSimulation.Extra.compare_correct
#print axioms Paper7.WordSimulation.Extra.resize_correct
#print axioms Paper7.WordSimulation.Extra.divide_total_correct
