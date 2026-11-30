import Paper7.WordMultiTapeRelation

/-! A serializable local instruction for tableau constraints. Conditional
copies use two opposite implications. A conditional fixed bit uses one
implication. All guard and destination bits are literal addresses. -/
namespace Paper7.WordSimulation.MultiTape.Rules
open DefinitionalCNF
variable {X J : Type}

abbrev Source (X : Type) := X ⊕ Bool

def value (v : X→Bool) (s : Source X) := Sum.elim v id s

structure Rule (X : Type) where
  guards : List (Literal X)
  target : X
  source : Source X

def Good (v : X→Bool) (r : Rule X) := (∀ l∈r.guards,v l.1=l.2) → v r.target=value v r.source

def implication (guards : List (Literal X)) (target : Literal X) : Clause X :=
  guards.map (fun (i,b)=>(i,!b)) ++ [target]

theorem implies_value (v : X→Bool) (guards : List (Literal X)) (e : Literal X) :
    clauseValue v (implication guards e)=true ↔ ((∀ l∈guards,v l.1=l.2) → v e.1=e.2) := by
  have lit (l : Literal X) : literalValue v l=true ↔ v l.1=l.2 := by
    obtain ⟨x,b⟩ := l
    cases b <;> simp [literalValue]
  have bad (l : Literal X) : literalValue v (l.1,!l.2)=true ↔ v l.1≠l.2 := by
    rw [lit]
    change v l.1 = !l.2 ↔ v l.1 ≠ l.2
    cases l.2 <;> cases v l.1 <;> decide
  simp only [clauseValue,implication,List.any_append,List.any_map,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,List.any_eq_true,
    Function.comp_apply,bad,lit]
  constructor
  · rintro (⟨l,hl,no⟩|yes) all
    · exact (no (all l hl)).elim
    · exact yes
  · intro h
    by_cases all : ∀ l∈guards,v l.1=l.2
    · exact Or.inr (h all)
    · push_neg at all
      exact Or.inl all

def compileRule (r : Rule X) : CNF X :=
  match r.source with
  | .inr b => [implication r.guards (r.target,b)]
  | .inl i =>
    [implication ((i,true)::r.guards) (r.target,true),implication ((i,false)::r.guards) (r.target,false)]

theorem rule_correct (v : X→Bool) (r : Rule X) : Holds (compileRule r) v ↔ Good v r := by
  obtain ⟨guard,out,src⟩ := r
  cases src with
  | inr b =>
    simp [compileRule,Holds,implies_value,Good,value]
  | inl i =>
    simp only [compileRule,Holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,implies_value,
      Good,value,Sum.elim_inl]
    cases v i <;> cases v out <;> simp

def compile (rs : List (Rule X)) := rs.flatMap compileRule

theorem compiled (rs : List (Rule X)) (v : X→Bool) :
    Holds (compile rs) v ↔ ∀r∈rs,Good v r := by
  rw [compile,GateClauses.flat_holds]
  simp only [rule_correct]

def loop (n : ℕ) (f : Fin n→List X) := (List.finRange n).flatMap f

def each {n : ℕ} (e : J≃Fin n) (f : J→List X) := loop n (fun i=>f (e.symm i))

theorem loop_all (n : ℕ) (f : Fin n→List X) (P : X→Prop) :
    (∀x∈loop n f,P x) ↔ ∀i x,x∈f i→P x := by
  simp [loop,List.mem_flatMap]
  tauto

theorem each_all {n : ℕ} (e : J≃Fin n) (f : J→List X) (P : X→Prop) :
    (∀x∈each e f,P x) ↔ ∀i x,x∈f i→P x := by
  rw [each,loop_all]
  exact ⟨fun h i=>by simpa using h (e i),fun h i=>h (e.symm i)⟩

theorem loop_size (n : ℕ) (f : Fin n→List X) (U : ℕ) (bound : ∀ i,(f i).length≤U) : (loop n f).length≤n*U := by
  unfold loop
  rw [List.length_flatMap]
  calc
    _ ≤ ((List.finRange n).map (fun _=>U)).sum := by
      induction List.finRange n with
      | nil => rfl
      | cons i xs ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (bound i) ih
    _ = _ := by simp

theorem compile_size (R : List (Rule X)) : (compile R).length≤2*R.length := by
  induction R with
  | nil => simp [compile]
  | cons r rs ih =>
    have one : (compileRule r).length≤2 := by cases r with | mk g o s=>cases s <;> simp [compileRule]
    change (compileRule r++compile rs).length≤_
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    omega

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.compiled
