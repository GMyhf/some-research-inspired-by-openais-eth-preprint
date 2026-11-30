import Paper7.QuadraticVerifierSelected
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! Computable coordinate numbering for an arbitrary actual gate cut.
The selected positions are sorted in their existing DAG index order. -/

namespace Paper7.QuadraticVerifier.SelectedIndex
open Selected SharedCircuit TruthCNF

def chosen {n : ℕ} (c : Fin n→Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j=>c j=true

def count {n : ℕ} (c : Fin n→Bool) : ℕ := (chosen c).card

def chooseEquiv {n : ℕ} (c : Fin n→Bool) : Sel c ≃ ↥(chosen c) where
  toFun j:=⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩⟩
  invFun j:=⟨j.val,(Finset.mem_filter.mp j.property).2⟩
  left_inv _:=rfl
  right_inv _:=rfl

def index {n : ℕ} (c : Fin n→Bool) : Sel c ≃ Fin (count c) :=
  (chooseEquiv c).trans ((chosen c).orderIsoOfFin rfl).toEquiv.symm

theorem count_card {n : ℕ} (c : Fin n→Bool) : count c=Fintype.card (Sel c) := by
  simpa using (Fintype.card_congr (index c)).symm

theorem count_le {n : ℕ} (c : Fin n→Bool) : count c≤n := by
  simpa [count] using Finset.card_le_univ (chosen c)

def input {n w : ℕ} (c : Fin n→Bool) : (Fin w ⊕ Sel c) ≃ Fin (w+count c) :=
  (Equiv.sumCongr (Equiv.refl _) (index c)).trans finSumFinEquiv

def unitIndex : Unit ≃ Fin 1 where
  toFun _:=0
  invFun _:=()
  left_inv _:=rfl
  right_inv i:=Subsingleton.elim _ i

def output {n : ℕ} (c : Fin n→Bool) : (Sel c ⊕ Unit) ≃ Fin (count c+1) :=
  (Equiv.sumCongr (index c) unitIndex).trans finSumFinEquiv

def bitEquiv : Bool ≃ F where
  toFun:=GateRows.bit
  invFun v:=decide (v=1)
  left_inv b:=by cases b <;> decide
  right_inv v:=by decide +revert

def assignment {n w : ℕ} (c : Fin n→Bool) :
    ((Fin w→Bool) × (Sel c→Bool)) ≃ X (w+count c) where
  toFun v i:=bitEquiv (Sum.elim v.1 v.2 ((input c).symm i))
  invFun y:=(fun i=>bitEquiv.symm (y (input c (.inl i))),
    fun i=>bitEquiv.symm (y (input c (.inr i))))
  left_inv v:=by
    apply Prod.ext <;> funext i <;> simp
  right_inv y:=by
    funext i
    generalize e:(input c).symm i=j
    have hi:input c j=i:=by rw [←e];exact (input c).apply_symm_apply i
    cases j with
    | inl j=>simpa only [e,Sum.elim_inl,Equiv.apply_symm_apply] using congrArg y hi
    | inr j=>simpa only [e,Sum.elim_inr,Equiv.apply_symm_apply] using congrArg y hi

def equation {n w : ℕ} (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (j : Fin (count c+1)) (y : X (w+count c)) : F :=
  let v:=(assignment c).symm y
  Selected.equation p o c v.1 v.2 ((output c).symm j)

theorem all_zero {n w : ℕ} (p : Program (Gate (Fin w)) n) (o : Fin n) (c : Fin n→Bool)
    (v : (Fin w→Bool) × (Sel c→Bool)) :
    (∀ j,equation p o c j (assignment c v)=0) ↔
      ∀ j,Selected.equation p o c v.1 v.2 j=0 := by
  simp only [equation,Equiv.symm_apply_apply]
  constructor
  · intro h j;simpa only [Equiv.symm_apply_apply] using h (output c j)
  · intro h j;exact h _

theorem coordinates {n w : ℕ} (c : Fin n→Bool) :
    Fintype.card (Fin w ⊕ Sel c)=w+count c ∧
    Fintype.card (Sel c ⊕ Unit)=count c+1 ∧ count c≤n := by
  exact ⟨by simp [count_card],by simp [count_card],count_le c⟩

#print axioms assignment
#print axioms all_zero
#print axioms coordinates
end Paper7.QuadraticVerifier.SelectedIndex
