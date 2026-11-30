import Paper7.TruthParallel
import Paper7.FiniteThreshold

/-! All word-prefix flags from actual Boolean instructions, with shared
parent flags and no word-comparison or decoder oracle. -/

namespace Paper7.BooleanPrefix

open SharedCircuit TruthComposition

variable {I : Type}

structure Built (I : Type) (b : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  out : (Fin b → Bool) → Fin length

def prepare {b : ℕ} (p : Built I b) (i : I) : Program (TruthCNF.Gate I) (p.length+2) :=
  .push (.push p.body (.input i)) (.binary (fun a _ => !a) 0 0)

def gate {b : ℕ} (p : Built I b) (a : Fin (b+1) → Bool) : TruthCNF.Gate I (p.length+2) :=
  .binary (· && ·) (if a 0 then (0 : Fin (p.length+1)).succ else 0)
    (p.out (fun j => a j.succ)).succ.succ

def build : (b : ℕ) → (Fin b → I) → Built I b
  | 0, _ => ⟨1,.push .empty (.constant true),fun _ => 0⟩
  | b+1, ids =>
    let p := build b (fun j => ids j.succ)
    let t := TruthParallel.emit (prepare p (ids 0)) (2^(b+1))
      (fun j => gate p (FiniteThreshold.digits (b+1) j.val))
    ⟨t.length,t.body,fun a => t.fresh ⟨FiniteThreshold.number a,FiniteThreshold.number_lt a⟩⟩

theorem digits_number (b : ℕ) (a : Fin b → Bool) :
    FiniteThreshold.digits b (FiniteThreshold.number a)=a := by
  apply FiniteThreshold.number_injective b
  exact FiniteThreshold.number_digits b _ (FiniteThreshold.number_lt a)

theorem length (b : ℕ) (ids : Fin b → I) : (build b ids).length+1=2^(b+1)+2*b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [build,TruthParallel.length]
    have hh := ih (fun j => ids j.succ)
    rw [pow_succ (2:ℕ) (b+1)]
    omega

theorem correct (b : ℕ) (ids : Fin b → I) (x : I → Bool) (a : Fin b → Bool) :
    (build b ids).body.run (TruthCNF.Gate.value x) ((build b ids).out a)=true ↔
      a=(fun j => x (ids j)) := by
  induction b with
  | zero => simp [build,Program.run,TruthCNF.Gate.value,funext_iff]
  | succ b ih =>
    let p := build b (fun j => ids j.succ)
    change (TruthParallel.emit (prepare p (ids 0)) (2^(b+1))
      (fun j => gate p (FiniteThreshold.digits (b+1) j.val))).body.run (TruthCNF.Gate.value x)
      ((TruthParallel.emit (prepare p (ids 0)) (2^(b+1))
        (fun j => gate p (FiniteThreshold.digits (b+1) j.val))).fresh
        ⟨FiniteThreshold.number a,FiniteThreshold.number_lt a⟩)=true ↔ _
    rw [(TruthParallel.correct ..).2,digits_number]
    simp only [gate,TruthCNF.Gate.value,apply_ite,prepare,Program.run,Fin.cases_succ,Fin.cases_zero]
    change ((if a 0 then x (ids 0) else !x (ids 0)) &&
      p.body.run (TruthCNF.Gate.value x) (p.out (fun j => a j.succ)))=true ↔ _
    rw [Bool.and_eq_true]
    have ht := ih (fun j => ids j.succ) (fun j => a j.succ)
    change (p.body.run (TruthCNF.Gate.value x) (p.out (fun j => a j.succ))=true ↔
      (fun j : Fin b => a j.succ)=(fun j : Fin b => x (ids j.succ))) at ht
    rw [ht]
    have hh : (if a 0 then x (ids 0) else !x (ids 0))=true ↔ a 0=x (ids 0) := by
      cases a 0 <;> cases x (ids 0) <;> decide
    rw [hh]
    constructor
    · rintro ⟨h0,hs⟩
      funext j
      exact Fin.cases h0 (fun i => congrFun hs i) j
    · intro h
      exact ⟨congrFun h 0,funext (fun j => congrFun h j.succ)⟩

#print axioms digits_number
#print axioms length
#print axioms correct

end Paper7.BooleanPrefix
