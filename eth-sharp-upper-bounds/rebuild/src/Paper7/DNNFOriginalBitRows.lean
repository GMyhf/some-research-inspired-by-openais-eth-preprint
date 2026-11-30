import Paper7.DNNFOriginalWork
import Paper7.DNNFOriginalCNF
import Paper7.WordMemorySortCircuit

/-! Direct bit-gate evaluation of signed source clauses on an indexed original
bag. Both literal names and bag coordinate names are data bits. Each physical
comparison reads the whole public address field. -/
namespace Paper7.DNNF.OrdinaryTree.BitRows
open WordSimulation WordSimulation.Arithmetic DefinitionalCNF

structure Cell (I : Type) (a : ℕ) where
  key : Fin a → I
  value : I

structure Signed (I : Type) (a : ℕ) where
  key : Fin a → I
  polarity : I

def keyValue {I : Type} {a : ℕ} (v : I→Bool) (p : Fin a → I) := bitWord (v ∘ p)

/-- Gather all true matching cells. Consistent bag rows assign the same
Boolean value whenever an address appears redundantly. Missing names read zero. -/
def lookup {I : Type} {a : ℕ} (p : Fin a → I) : List (Cell I a) → Block I Unit
  | [] => .constant false
  | c :: cs => Block.combine (· || ·)
      (Block.combine (· && ·) (Block.equal a p c.key) (.input c.value)) (lookup p cs)

theorem eq_key {I : Type} {a : ℕ} (v : I→Bool) (p q : Fin a→I) :
    (Block.equal a p q).run v () = decide (keyValue v p = keyValue v q) := by
  rw [Block.run_equal,decide_eq_decide]
  change (∀ i, (v ∘ p) i = (v ∘ q) i) ↔ bitWord (v ∘ p) = bitWord (v ∘ q)
  rw [←funext_iff]
  constructor
  · exact congrArg bitWord
  · intro h
    simpa only [bits_bitWord] using congrArg bits h

def valuation {I : Type} {a : ℕ} (v : I → Bool) (cs : List (Cell I a)) (k : BitVec a) :=
  cs.any (fun c => decide (k = keyValue v c.key) && v c.value)

theorem lookup_correct {I : Type} {a : ℕ} (v : I→Bool) (p : Fin a → I) (cs : List (Cell I a)) :
    (lookup p cs).run v () = valuation v cs (keyValue v p) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [lookup,Block.run_combine,Block.run_input,eq_key,ih,valuation,List.any_cons]

theorem lookup_cost {I : Type} {a : ℕ} (p : Fin a → I) (cs : List (Cell I a)) :
    (lookup p cs).gates = cs.length*(2*a+3)+1 := by
  induction cs with
  | nil => simp [lookup,Block.gates]
  | cons c cs ih =>
    simp only [lookup,Block.gates_combine,Block.gates_equal,Block.gates_input,ih,List.length_cons]
    rw [Nat.succ_mul cs.length]
    omega

def actual {I : Type} {a : ℕ} (v : I→Bool) (l : Signed I a) : Literal (BitVec a) :=
  (keyValue v l.key,v l.polarity)

def clause {I : Type} {a : ℕ} (cs : List (Cell I a)) : List (Signed I a) → Block I Unit
  | [] => .constant false
  | l :: ls => Block.combine (· || ·)
      (Block.combine (· == ·) (lookup l.key cs) (.input l.polarity)) (clause cs ls)

theorem clause_correct {I : Type} {a : ℕ} (v : I→Bool) (cs : List (Cell I a)) (ls : List (Signed I a)) :
    (clause cs ls).run v () = clauseValue (valuation v cs) (ls.map (actual v)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [clause,Block.run_combine,Block.run_input,lookup_correct,ih,clauseValue,List.map_cons,
      List.any_cons,literalValue,actual]
    cases valuation v cs (keyValue v l.key) <;> cases v l.polarity <;> rfl

theorem clause_cost {I : Type} {a : ℕ} (cs : List (Cell I a)) (ls : List (Signed I a)) :
    (clause cs ls).gates = ls.length * (cs.length*(2*a+3)+3)+1 := by
  induction ls with
  | nil => simp [clause,Block.gates]
  | cons l ls ih =>
    simp only [clause,Block.gates_combine,Block.gates_input,lookup_cost,ih,List.length_cons]
    rw [Nat.succ_mul ls.length]
    omega

def formula {I : Type} {a : ℕ} (cs : List (Cell I a)) : List (List (Signed I a)) → Block I Unit
  | [] => .constant true
  | l::ls => Block.combine (· && ·) (clause cs l) (formula cs ls)

def literals (F : List (List α)) := (F.map List.length).sum

theorem formula_correct {I : Type} {a : ℕ} (v : I→Bool) (cs : List (Cell I a)) (f : List (List (Signed I a))) :
    (formula cs f).run v () = true ↔ Holds (f.map (List.map (actual v))) (valuation v cs) := by
  induction f with
  | nil => simp [formula,Block.run,Holds]
  | cons l ls ih =>
    simp only [formula,Block.run_combine,Bool.and_eq_true,clause_correct,ih,List.map_cons,Holds,List.mem_cons,
      forall_eq_or_imp]

theorem formula_cost {I : Type} {a : ℕ} (cs : List (Cell I a)) (f : List (List (Signed I a))) :
    (formula cs f).gates = literals f * (cs.length*(2*a+3)+3)+2*f.length+1 := by
  induction f with
  | nil => simp [formula,Block.gates,literals]
  | cons l ls ih =>
    have lit : literals (l::ls) = l.length+literals ls := rfl
    simp only [formula,Block.gates_combine,clause_cost,ih,lit,List.length_cons,Nat.add_mul]
    omega

/-- A physical address and value for each cell are the inputs. On every
coordinate in the bag, correct cell contents recover the given assignment. -/
theorem valuation_agrees {I : Type} {a : ℕ} (v : I→Bool) (cs : List (Cell I a)) (z : BitVec a→Bool)
    (contents : ∀ c∈cs,v c.value = z (keyValue v c.key)) {k : BitVec a}
    (occurs : ∃ c∈cs,keyValue v c.key = k) : valuation v cs k = z k := by
  cases h : z k
  · apply Bool.eq_false_iff.mpr
    intro truth
    obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp truth
    rw [Bool.and_eq_true,decide_eq_true_eq] at hit
    rw [contents c hc,←hit.1,h] at hit
    exact Bool.noConfusion hit.2
  · apply List.any_eq_true.mpr
    obtain ⟨c,hc,eq⟩ := occurs
    exact ⟨c,hc,by simp [eq,contents c hc,h]⟩

theorem source_row {I : Type} {a : ℕ} (v : I→Bool) (cs : List (Cell I a))
    (f : List (List (Signed I a))) (z : BitVec a→Bool)
    (contents : ∀ c∈cs,v c.value = z (keyValue v c.key))
    (contained : ∀ l∈f,∀ d∈l,∃ c∈cs,keyValue v c.key=keyValue v d.key) :
    (formula cs f).run v () = true ↔ Holds (f.map (List.map (actual v))) z := by
  rw [formula_correct]
  apply forall_congr'
  intro row
  apply forall_congr'
  intro mem
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  change (l.map (actual v)).any _ = true ↔ (l.map (actual v)).any _ = true
  simp only [List.any_map,List.any_eq_true]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  simp [literalValue,actual,valuation_agrees v cs z contents (contained l hl d hd)]

end Paper7.DNNF.OrdinaryTree.BitRows
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.source_row
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.formula_cost
