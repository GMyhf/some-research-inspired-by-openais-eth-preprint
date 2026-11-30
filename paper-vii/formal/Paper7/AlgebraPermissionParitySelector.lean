import Paper7.AlgebraPermissionProbeTranscript

/-! Parity of the full physical sign array requires every sign in an adaptive
query model, although each of its two selector indicators has two local
products across every cut. -/

namespace Paper7.PermissionParitySelector

open Finset PermissionProbeTranscript
open scoped BigOperators Classical

variable {I O : Type} [Fintype I] [DecidableEq I]

def bit (b : Bool) : ZMod 2 := b.toNat
def parity (x : I → Bool) : ZMod 2 := ∑ i, bit (x i)

def choose (p : Probe I O) (x : I → Bool) : O :=
  match p with
  | .done out => out
  | .read i yes no => if x i then choose yes x else choose no x

def queries (p : Probe I O) (x : I → Bool) : Finset I :=
  match p with
  | .done _ => ∅
  | .read i yes no => insert i (if x i then queries yes x else queries no x)

omit [Fintype I] in
theorem same_path (p : Probe I O) (x y : I → Bool) (same : ∀ i ∈ queries p x, x i=y i) :
    choose p x=choose p y := by
  induction p with
  | done _ => rfl
  | read i yes no hy hn =>
    have ei := same i (mem_insert_self ..)
    cases h : x i
    · have e : y i=false := ei.symm.trans h
      simp only [queries,h,Bool.false_eq_true,if_false] at same
      simpa only [choose,h,e,Bool.false_eq_true,if_false] using hn (fun j hj => same j (mem_insert_of_mem hj))
    · have e : y i=true := ei.symm.trans h
      simp only [queries,h,if_true] at same
      simpa only [choose,h,e,if_true] using hy (fun j hj => same j (mem_insert_of_mem hj))

theorem flip (x : I→Bool) (i : I) : parity (Function.update x i (!(x i))) ≠ parity x := by
  unfold parity
  let y := Function.update x i (!(x i))
  have other : (∑ j ∈ univ.erase i, bit (y j)) = ∑ j ∈ univ.erase i, bit (x j) := by
    apply sum_congr rfl
    intro j hj
    simp [y,(mem_erase.mp hj).1]
  change (∑ j, bit (y j)) ≠ _
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ (fun j=>bit (x j)) (mem_univ i),other]
  intro h
  have one := add_left_cancel h
  change bit (Function.update x i (!(x i)) i) = bit (x i) at one
  rw [Function.update_self] at one
  cases v : x i <;> rw [v] at one <;> revert one <;> decide

theorem all_pins (p : Probe I (ZMod 2)) (correct : ∀ x, choose p x=parity x) (x : I→Bool) :
    queries p x=univ := by
  apply eq_univ_of_forall
  intro i
  by_contra missing
  let y := Function.update x i (!(x i))
  have h := same_path p x y (fun j hj => by
    have ne : j≠i := fun eq => missing (eq ▸ hj)
    simp [y,ne])
  exact flip x i ((correct y).symm.trans (h.symm.trans (correct x)))

variable (cut : Finset I)

def localSum (c : Finset I) (x : c → Bool) : ZMod 2 := ∑ i : c, bit (x i)

theorem splits (x : I→Bool) :
    localSum cut (fun i=>x i.val) + localSum cutᶜ (fun i=>x i.val) = parity x := by
  unfold localSum parity
  rw [sum_coe_sort cut (fun i=>bit (x i)),sum_coe_sort cutᶜ (fun i=>bit (x i))]
  exact sum_add_sum_compl ..

def row (h : ZMod 2) (x : cut→Bool) : ℚ := if localSum cut x=h then 1 else 0

def col (target h : ZMod 2) (x : ↥(cutᶜ : Finset I)→Bool) : ℚ := if h+localSum cutᶜ x=target then 1 else 0

theorem selector (target : ZMod 2) (x : I→Bool) :
    (∑ h : ZMod 2, row cut h (fun i=>x i.val) * col cut target h (fun i=>x i.val)) =
      if parity x=target then (1:ℚ) else 0 := by
  rw [sum_eq_single (localSum cut (fun i=>x i.val))]
  · simp [row,col,splits]
  · intro h _ ne
    simp [row,ne.symm]
  · simp

#print axioms all_pins
#print axioms selector

end Paper7.PermissionParitySelector
