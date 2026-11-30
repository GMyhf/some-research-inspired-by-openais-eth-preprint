import Paper7.NormalBarrierQuotientWalsh
import Paper7.NormalBarrierPeriods
import Mathlib.Data.Vector.Basic

/-! Insert frequency records into a binary echelon basis of at most k
rows. The operation uses materialized vectors, scans a nonzero pivot,
and preserves the common annihilator of every input frequency. -/

namespace Paper7.NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier TraceSlices LinearMap
open scoped BigOperators

abbrev Row (k : ℕ) := Vector F k
abbrev Item (k : ℕ) := Fin k × Row k

def entry (r : Row k) (i : Fin k) := r[i.val]'i.isLt

def form (r : Row k) : Form k where
  toFun x := dot (entry r) x
  map_add' x y := by simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' s x := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

def packed (v : X k) : Row k := Vector.ofFn v
theorem entry_packed (v : X k) (i : Fin k) : entry (packed v) i=v i := by simp [entry,packed]

theorem all_forms (f : Form k) : form (packed (coeff f))=f := by
  apply LinearMap.ext
  intro x
  change dot (entry (packed (coeff f))) x=f x
  rw [expansion f x]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [entry_packed,mul_comm]

theorem unit_value (r : Row k) (i : Fin k) : form r (Pi.basisFun F (Fin k) i)=entry r i := by
  change (∑j,entry r j*(Pi.basisFun F (Fin k) i j))=_
  simp [Pi.basisFun_apply,Pi.single_apply,mul_ite]

def addRow (a b : Row k) : Row k := Vector.ofFn fun i => entry a i+entry b i

theorem entry_add (a b : Row k) (i : Fin k) : entry (addRow a b) i=entry a i+entry b i := by simp [entry,addRow]
theorem form_add (a b : Row k) (x : X k) : form (addRow a b) x=form a x+form b x := by
  change dot (entry (addRow a b)) x=_
  rw [show entry (addRow a b)=fun i=>entry a i+entry b i from funext (entry_add a b),dot_add]
  rfl

def clear (a : Item k) (q : Row k) : Row k := if entry q a.1=0 then q else addRow q a.2

theorem clear_pivot (a : Item k) (q : Row k) (active : entry a.2 a.1=1) : entry (clear a q) a.1=0 := by
  by_cases z : entry q a.1=0
  · simp [clear,z]
  · rw [clear,if_neg z,entry_add,(field_zero_or_one _).resolve_left z,active]; decide

theorem keep_zero (a : Item k) (q : Row k) (j : Fin k) (az : entry a.2 j=0) (qz : entry q j=0) :
    entry (clear a q) j=0 := by unfold clear; split <;> simp [entry_add,az,qz]

theorem clear_form (a : Item k) (q : Row k) (x : X k) (z : form a.2 x=0) : form (clear a q) x=form q x := by
  unfold clear
  split <;> simp [form_add,z]

def findPivot (q : Row k) := (List.finRange k).find? (fun i => entry q i≠0)

theorem find_some (q : Row k) {i : Fin k} (h : findPivot q=some i) : entry q i=1 := by
  have nz := List.find?_some h
  exact (field_zero_or_one _).resolve_left (by simpa using nz)

theorem find_none (q : Row k) (h : findPivot q=none) (i : Fin k) : entry q i=0 := by
  have z := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using z

inductive Ordered : List (Item k) → Prop
  | nil : Ordered []
  | cons (a : Item k) {as : List (Item k)} (on : entry a.2 a.1=1)
      (off : ∀t∈as,entry t.2 a.1=0) (tail : Ordered as) : Ordered (a::as)

def insertRow (q : Row k) : List (Item k) → List (Item k)
  | [] => match findPivot q with | none => [] | some i => [(i,q)]
  | a::as => a::insertRow (clear a q) as

theorem insert_zeros (q : Row k) (as : List (Item k)) (j : Fin k)
    (qz : entry q j=0) (old : ∀t∈as,entry t.2 j=0) : ∀t∈insertRow q as,entry t.2 j=0 := by
  induction as generalizing q with
  | nil =>
    simp only [insertRow]
    split <;> simp_all
  | cons a as ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | inside
    · exact old _ List.mem_cons_self
    · exact ih (clear a q) (keep_zero a q j (old a List.mem_cons_self) qz)
        (fun t h => old t (List.mem_cons_of_mem _ h)) t inside

theorem insert_ordered (as : List (Item k)) (o : Ordered as) (q : Row k) : Ordered (insertRow q as) := by
  induction o generalizing q with
  | nil =>
    simp only [insertRow]
    split
    · exact .nil
    · next i hi => exact .cons (i,q) (find_some q hi) (by simp) .nil
  | cons a on off tail ih =>
    exact .cons a on (insert_zeros _ _ _ (clear_pivot a q on) off) (ih _)

def annihilates (as : List (Item k)) (x : X k) := ∀t∈as,form t.2 x=0

theorem ann_nil (x : X k) : annihilates [] x := by simp [annihilates]
theorem ann_cons (a : Item k) (as : List (Item k)) (x : X k) :
    annihilates (a::as) x ↔ form a.2 x=0 ∧ annihilates as x := by simp [annihilates]

theorem insert_ann (q : Row k) (as : List (Item k)) (x : X k) :
    annihilates (insertRow q as) x ↔ form q x=0 ∧ annihilates as x := by
  induction as generalizing q with
  | nil =>
    simp only [insertRow]
    split
    · next no =>
        have z : form q x=0 := by
          change (∑i,entry q i*x i)=0
          simp [find_none q no]
        simp [z,ann_nil]
    · simp [annihilates]
  | cons a as ih =>
    rw [insertRow,ann_cons,ih,ann_cons]
    constructor
    · rintro ⟨az,qz,old⟩
      exact ⟨(clear_form a q x az).symm.trans qz,az,old⟩
    · rintro ⟨qz,az,old⟩
      exact ⟨az,(clear_form a q x az).trans qz,old⟩

def build : List (Row k) → List (Item k)
  | [] => []
  | q::qs => insertRow q (build qs)

theorem build_ordered (qs : List (Row k)) : Ordered (build qs) := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih => exact insert_ordered _ ih q

theorem build_ann (qs : List (Row k)) (x : X k) :
    annihilates (build qs) x ↔ ∀q∈qs,form q x=0 := by
  induction qs with
  | nil => simp [annihilates,build]
  | cons q qs ih => simp [build,insert_ann,ih]

def matrix (as : List (Item k)) : X k →ₗ[F] X as.length := LinearMap.pi (fun i => form (as.get i).2)

theorem matrix_onto (as : List (Item k)) (o : Ordered as) : Function.Surjective (matrix as) := by
  induction o with
  | nil => exact fun _ => ⟨0,funext (fun i => Fin.elim0 i)⟩
  | @cons a as on off tail ih =>
    intro y
    change X (as.length+1) at y
    obtain ⟨x,hx⟩ := ih (fun i => y i.succ)
    let d := y 0-form a.2 x
    let e := Pi.basisFun F (Fin k) a.1
    refine ⟨x+d • e,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change form a.2 (x+d • e)=y 0
      rw [map_add,map_smul,show form a.2 e=1 from (unit_value _ _).trans on,smul_eq_mul,mul_one]
      dsimp [d]; abel
    · change form (as.get j).2 (x+d • e)=y j.succ
      rw [map_add,map_smul,show form (as.get j).2 e=0 from (unit_value _ _).trans (off _ (List.get_mem _ _)),smul_zero,add_zero]
      exact congrFun hx j

theorem length_le (as : List (Item k)) (o : Ordered as) : as.length≤k := by
  have cap := Fintype.card_le_of_surjective _ (matrix_onto as o)
  simp only [card_cube] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap

end Paper7.NormalBarrier.QuotientRecovery.BinaryBasis

#print axioms Paper7.NormalBarrier.QuotientRecovery.BinaryBasis.build_ann
#print axioms Paper7.NormalBarrier.QuotientRecovery.BinaryBasis.matrix_onto
