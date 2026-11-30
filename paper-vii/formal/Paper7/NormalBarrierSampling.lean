import Paper7.NormalBarrierQuarter
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The actual finite rejection procedure: inspect a bounded sequence
of field draws and return its first nonzero value.  The all-zero tape
is its only failure, and zero-preserving permutations commute with the
procedure.  No uniform sampling oracle is assumed. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling
open scoped BigOperators
variable {K : Type*} [Zero K] [DecidableEq K]

def first : {r : ℕ} → (Fin r → K) → Option K
  | 0, _ => none
  | _+1, x => if x 0=0 then first (fun i=>x i.succ) else some (x 0)

theorem failure {r : ℕ} (x : Fin r → K) : first x=none ↔ ∀i,x i=0 := by
  induction r with
  | zero => simp [first]
  | succ r ih =>
    rw [first]
    by_cases h:x 0=0
    · rw [if_pos h,ih]
      constructor
      · intro ht i; exact Fin.cases h ht i
      · intro ht i; exact ht i.succ
    · rw [if_neg h]
      simp only [Option.some_ne_none,false_iff]
      exact fun ht=>h (ht 0)

theorem nonzero {r : ℕ} {x : Fin r → K} {z : K} (h:first x=some z) : z≠0 := by
  induction r with
  | zero => simp [first] at h
  | succ r ih =>
    rw [first] at h
    split_ifs at h with hz
    · exact ih h
    · exact (Option.some.inj h) ▸ hz

theorem observed {r : ℕ} {x : Fin r → K} {z : K} (h:first x=some z) : ∃i,x i=z := by
  induction r with
  | zero => simp [first] at h
  | succ r ih =>
    rw [first] at h
    split_ifs at h with hz
    · obtain ⟨i,hi⟩:=ih h;exact ⟨i.succ,hi⟩
    · exact ⟨0,Option.some.inj h⟩

theorem permuted {r : ℕ} (x : Fin r → K) (ρ : K≃K) (zero : ρ 0=0) :
    first (fun i=>ρ (x i))=Option.map ρ (first x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have eq : ρ (x 0)=0 ↔ x 0=0 := by
      constructor
      · intro h;exact ρ.injective (h.trans zero.symm)
      · intro h;rw [h,zero]
    simp only [first,eq]
    split_ifs with h
    · exact ih (fun i=>x i.succ)
    · rfl

def rename {r : ℕ} (ρ : K≃K) : (Fin r→K)≃(Fin r→K) where
  toFun x i:=ρ (x i)
  invFun x i:=ρ.symm (x i)
  left_inv x:=by funext i;exact ρ.symm_apply_apply _
  right_inv x:=by funext i;exact ρ.apply_symm_apply _

abbrev fiber {r : ℕ} (z : K) := {x : Fin r→K // first x=some z}

def exchange {r : ℕ} (a b : K) (ha:a≠0) (hb:b≠0) : fiber (r:=r) a≃fiber (r:=r) b where
  toFun x:=⟨rename (Equiv.swap a b) x.val,by
    have hz:Equiv.swap a b (0:K)=0:=Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
    change first (fun i=>Equiv.swap a b (x.val i))=some b
    rw [permuted _ _ hz,x.property];simp⟩
  invFun x:=⟨rename (Equiv.swap a b) x.val,by
    have hz:Equiv.swap a b (0:K)=0:=Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
    change first (fun i=>Equiv.swap a b (x.val i))=some a
    rw [permuted _ _ hz,x.property];simp⟩
  left_inv x:=by apply Subtype.ext;funext i;exact Equiv.swap_apply_self a b _
  right_inv x:=by apply Subtype.ext;funext i;exact Equiv.swap_apply_self a b _

theorem uniform [Fintype K] {r : ℕ} (a b : K) (ha:a≠0) (hb:b≠0) :
    Fintype.card (fiber (r:=r) a)=Fintype.card (fiber (r:=r) b) :=
  Fintype.card_congr (exchange a b ha hb)

theorem failure_tapes [Fintype K] (r : ℕ) :
    (Finset.univ.filter (fun x : Fin r→K => first x=none)).card=1 := by
  have eq:Finset.univ.filter (fun x : Fin r→K => first x=none)={fun _=>0} := by
    ext x;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,failure]
    exact ⟨fun h=>funext h,fun h i=>congrFun h i⟩
  rw [eq,Finset.card_singleton]

end Paper7.NormalBarrier.Sampling
#print axioms Paper7.NormalBarrier.Sampling.uniform
#print axioms Paper7.NormalBarrier.Sampling.failure_tapes
