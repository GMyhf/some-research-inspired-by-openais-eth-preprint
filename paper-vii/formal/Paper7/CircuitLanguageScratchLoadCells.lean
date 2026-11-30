import Paper7.CircuitLanguageScratchFiles
import Paper7.CircuitLanguageScratchRight

/-! Fill the transported input tape from a prefix of the incoming
record. Every copied bit occupies a real cell, including a trailing
zero, and every touched scratch position has a matching visit mark. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter

def raised (h : Fin k) (o : Fin k→ℤ) (j : ℤ) (i : Fin k) := if i=h then o i+j else o i
def loaded (h : Fin k) (o : Fin k→ℤ) (x : Word) : Store (Fin k) :=
  ⟨raised h o x.length,fun i z b=>if i=h then outTape x.reverse (z-o i) b else false⟩
def seen (h : Fin k) (o : Fin k→ℤ) (j : ℕ) : Extent k := ⟨o,raised h o j⟩
theorem loaded_nil (h : Fin k) (o : Fin k→ℤ) : loaded h o []=blank o := by
  simp [loaded,blank,outTape]
  funext i;simp [raised]

theorem pushed (h : Fin k) (o : Fin k→ℤ) (x : Word) (v : Bool) :
    change (loaded h o x) (selected h 2 (some (dataBit v)))=loaded h o (x++[v]) := by
  simp only [change,loaded,selected,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  congr 1
  · funext i;by_cases same:i=h <;> simp [raised,same,displacement,add_assoc]
  · funext i z b
    by_cases same:i=h
    · subst i
      have eq : z=o h+x.length ↔ z-o h=x.length := by omega
      simp [update,raised,eq,outTape,dataBit]
    · simp [update,same]

theorem flagged (h : Fin k) (o : Fin k→ℤ) (j : ℕ) :
    update (raised h o j) (flags (seen h o (j-1))) (markOne h)=flags (seen h o j) := by
  funext i z b
  by_cases same:i=h
  · subst i
    change (if z=raised h o j h then _ else _)=_
    have head (v : ℕ) : raised h o v h=o h+v := if_pos rfl
    have active : markOne h h=some (solid true) := if_pos rfl
    simp only [head,active,Option.elim_some,solid,flags,seen,markBit]
    by_cases hit : z=o h+j
    · rw [if_pos hit,decide_eq_true (by omega : o h≤z ∧ z≤o h+j)]
    · rw [if_neg hit];apply decide_eq_decide.mpr;omega
  · have ext (j : ℕ) : raised h o j i=o i := if_neg same
    have away : markOne h i=none := if_neg same
    simp only [update,away,Option.elim_none,flags,seen,ext]
    by_cases h:z=o i <;> simp [h]

theorem initial_marks (o : Fin k→ℤ) : update o (fun _ _ _=>false) (allMarks true)=flags (single o) := by
  funext i z b
  change (if z=o i then true else false)=decide (o i≤z ∧ z≤o i)
  by_cases eq : z=o i <;> simp [eq]
  omega

theorem covered_input (h : Fin k) (o : Fin k→ℤ) (x : Word) : Covers (loaded h o x) (seen h o x.length) := by
  constructor
  · intro i;by_cases same:i=h <;> simp [loaded,seen,raised,same]
  · intro i z b hz
    by_cases same:i=h
    · subst i
      simp only [seen,raised,ite_true,eq_self] at hz
      simp only [loaded,ite_true,eq_self]
      rcases hz with past|future
      · exact left_blank _ _ (by omega) b
      · apply Counter.blank
        simp only [List.length_reverse];omega
    · simp [loaded,same]

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.pushed
