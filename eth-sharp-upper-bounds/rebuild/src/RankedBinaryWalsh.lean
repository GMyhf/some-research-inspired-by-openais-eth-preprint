import RankedBinaryLocal
import SharpWalshExistence
import SharpCayleyGraph

namespace ETHSharpOuter.BinaryWalsh
set_option maxHeartbeats 800000
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence
open ETHSharpOuter.BinaryLocal

def bitF2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.val=1)
  left_inv b := by cases b <;> decide
  right_inv x := by
    apply ZMod.val_injective
    by_cases a : x.val=1
    · simp only [a, decide_true, if_true, ZMod.val_one]
    · have h : x.val=0 := by have := x.val_lt; omega
      simp [h]

def shiftAt (r D rank : ℕ) : Fin D → Cube r :=
  fun i j => bitF2 (matrixAt D r rank i j)

theorem shiftAt_surjective (r D : ℕ) (s : Fin D → Cube r) :
    ∃ rank < 2^(D*r), shiftAt r D rank = s := by
  obtain ⟨rank,hh,hEq⟩ := matrixAt_surjective D r (fun i j => bitF2.symm (s i j))
  refine ⟨rank,hh,?_⟩
  unfold shiftAt
  rw [hEq]
  exact funext (fun i => funext (fun j => bitF2.apply_symm_apply _))

def rankedShift (r D q : ℕ) : Option ℕ :=
  rankedFind (fun rank => decide (Good q (shiftAt r D rank))) (2^(D*r)) 0

theorem rankedShift_sound (r D q rank : ℕ) (hq : 1 ≤ q) (h : rankedShift r D q = some rank) :
    rank <2^(D*r) ∧ (graph (shiftAt r D rank)).HasMixing (1/(q:ℝ)) := by
  have got := ranked_hit _ _ _ _ h
  refine ⟨by simpa using got.2.1,?_⟩
  apply hasMixing_of_smallWalsh (shiftAt r D rank) (1/(q:ℝ)) (by positivity)
  exact (good_iff_smallWalsh hq _).mp (of_decide_eq_true got.2.2.1)

theorem rankedShift_complete (r D q : ℕ) (hq : 1≤q)
    (degree : r=0 ∨ 8*q^2*(r+1) ≤ D) : ∃ rank, rankedShift r D q = some rank := by
  have good : ∃ s : Fin D → Cube r, Good q s := by
    rcases degree with rfl | b
    · refine ⟨fun _ _ => 0,?_⟩
      intro a ha
      exfalso
      apply ha
      funext i
      exact Fin.elim0 i
    · obtain ⟨s,hs⟩ := exists_smallWalsh r D q hq b
      exact ⟨s,(good_iff_smallWalsh hq _).mpr hs⟩
  obtain ⟨s,hs⟩ := good
  obtain ⟨rank,hr,hEq⟩ := shiftAt_surjective r D s
  cases g : rankedShift r D q with
  | none =>
    have no := (ranked_none_iff _ _ _).mp g rank (by omega) (by simpa using hr)
    simp [hEq,hs] at no
  | some j => exact ⟨j,rfl⟩

#print axioms rankedShift_sound
#print axioms rankedShift_complete
end ETHSharpOuter.BinaryWalsh


