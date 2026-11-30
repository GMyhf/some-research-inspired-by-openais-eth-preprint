import FixedHardDispatch
import FixedCanonicalInterface

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open CanonicalDispatch CodeNormalization SharpETH.Ordinary
open scoped Classical

abbrev HardInput (k : ℕ) :=
  {i : CanonicalDispatch.Input // physicallyCanonical i.rows ∧ easyRows i.rows = false ∧ widthOK k i}

theorem hard_no_empty (i : CanonicalDispatch.Input) (hard : easyRows i.rows = false) :
    i.rows ≠ [] ∧ ∀ row∈i.rows, row ≠ [] := by
  constructor
  · intro nil
    simp [easyRows,nil] at hard
  · intro r hr nil
    subst r
    have flag : hasEmpty i.rows = true :=
      List.any_eq_true.mpr ⟨[],hr,rfl⟩
    simp [easyRows,flag] at hard

theorem hard_n_positive (i : CanonicalDispatch.Input) (hard : easyRows i.rows=false) :
    0 < i.n := by
  obtain ⟨rn,er⟩ := hard_no_empty i hard
  cases hr : i.rows with
  | nil => exact (rn hr).elim
  | cons r rs =>
    have hm : r∈i.rows := by rw [hr]; simp
    cases r with
    | nil => exact (er [] hm rfl).elim
    | cons c cs =>
      exact (Nat.zero_le (c/2)).trans_lt (inputLegal i _ hm c (by simp))

def hardAsPos (k : ℕ) (i : HardInput k) : PosInput k :=
  ⟨i.val,hard_n_positive i.val i.property.2.1,i.property.2.2⟩

def hardClauses (k : ℕ) (i : HardInput k) : List i.val.F :=
  orderedClauses i.val.exactRows

theorem hardClauseProperties (k : ℕ) (i : HardInput k) :
    (hardClauses k i).Nodup ∧ (∀ C : i.val.F, C∈hardClauses k i) ∧
    (hardClauses k i).length = i.val.rows.length :=
  let h := relation_to_ordered_clauses i.val.exactRows i.property.1
  ⟨h.1,h.2.1,h.2.2.1⟩

def hardDescriptor (k : ℕ) (i : HardInput k) : Raw.Input :=
  let h := hardClauseProperties k i
  positiveDescriptor k (hardAsPos k i) (hardClauses k i) h.1 h.2.1

/-- Single fixed k machine for all densities and all physically canonical
inputs, including trivial branches. Only the actual nontrivial
canonical→native source producer remains explicit. -/
theorem fixed_from_hard_producer (k : ℕ)
    (producer : Computes (fun i : HardInput k=>src i.val) (fun i=>(hardDescriptor k i).source)) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B e K : ℕ,
      ∀ i : CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
        ∀ density : ℝ, 0 ≤ density →
        (easyRows i.rows = false → (i.F.card : ℝ) ≤ density * i.n) →
        let P := B*(size i)^e
        ∃ t : ℕ, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) t P := by
  obtain ⟨D,d,A,a,K,run⟩ := canonical_uniform_once_produced
    (fun i : HardInput k=>i.val.n) (fun i=>i.val.rows) (fun i=>i.val.F)
    (hardClauses k) (fun i=>(hardClauseProperties k i).1)
    (fun i=>(hardClauseProperties k i).2.1) (fun i=>hard_n_positive i.val i.property.2.1)
    k (fun i=>inputWidth (hardAsPos k i)) (fun i=>inputLegal i.val)
    (fun i=>inputCompat i.val) (fun i=>i.property.2.2)
    (fun i=>(hardClauseProperties k i).2.2.le) producer
  have positive : NontrivialSolver k D d A a K := by
    intro i canonical easy width density hd hs
    exact run ⟨i,canonical,easy,width⟩ density hd hs
  obtain ⟨Z,o,B,e,go⟩ := uniform_trivial_dispatch k D d A a K positive
  exact ⟨Z,o,B,e,K,go⟩

#print axioms hard_no_empty
#print axioms hard_n_positive
#print axioms fixed_from_hard_producer
end SharpETH.Fixed.ConcreteNative
