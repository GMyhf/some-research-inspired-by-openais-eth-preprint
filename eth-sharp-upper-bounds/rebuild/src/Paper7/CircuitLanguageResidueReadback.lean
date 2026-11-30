import Paper7.CircuitLanguageResidueVerdict
import Paper7.WordMultiTapeTableauMotion

namespace Paper7.CircuitLanguages.Preparation.ResidueVerdict
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def copyBack (F : Family k) (a b : Term k):=Family.seq F (gateTemplate a a b (fun z _=>z))
theorem back (N : ℕ) (F : Family k) (a b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (z : Bool)
    (result_ : ∀m,agree N m raw→let s:=rows 0 m (F.rows v)
      s (a.eval v)=z ∧ ∀i : ℕ,i<b.eval v→ s i=m i) :
    Works N (copyBack F a b) b v raw z:=by
  intro m input
  let s:=rows 0 m (F.rows v)
  obtain ⟨bit,same⟩:=result_ m input
  obtain ⟨copied,old⟩:=singleton a a b (fun z _=>z) v s
  simp only [copyBack,Family.rows,rows_append]
  exact ⟨copied.trans bit,fun i hi=>(old i hi).trans (same i hi)⟩

theorem formula (N : ℕ) (f : Formula k) (b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool)
    (bounded : f.safe v N) (room : N≤b.eval v) :
    Works N (f.source b) b v raw (f.value v raw):=by
  intro m data;rw [f.compiled]
  exact ⟨((f.tree v).real m _ ((f.tree v).increase room bounded)).trans ((f.tree v).congr_mem m raw _ bounded data),
    unchanged m _ _ ((f.tree v).writes _)⟩

def every (n : Term k) (p : Formula (k+1)):Formula k:=Formula.same false (.any n (Formula.same false p))
theorem every_iff (n : Term k) (f : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (every n f).value v m=true ↔ ∀i<n.eval v,f.value (extend v i) m=true:=by
  simp only [every,Formula.same_value,Formula.any_value,decide_eq_true_eq,List.any_eq_false,List.mem_range]
  simp

theorem same_safe (f : Formula k) (b : Bool) (v : Fin k→ℕ) (N : ℕ) (ok : f.safe v N) :
    (Formula.same b f).safe v N:=by
  cases b with | false=>exact ⟨ok,trivial⟩ | true=>exact ok
theorem every_safe (n : Term k) (f : Formula (k+1)) (v : Fin k→ℕ) (N : ℕ)
    (ok : ∀i<n.eval v,f.safe (extend v i) N) : (every n f).safe v N:=by
  apply same_safe
  exact (Formula.any_safe ..).mpr (fun i hi=>same_safe _ _ _ _ (ok i hi))


end Paper7.CircuitLanguages.Preparation.ResidueVerdict
#print axioms Paper7.CircuitLanguages.Preparation.ResidueVerdict.back
#print axioms Paper7.CircuitLanguages.Preparation.ResidueVerdict.every_iff
