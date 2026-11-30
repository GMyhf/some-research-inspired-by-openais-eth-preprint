import Paper7.WordMultiTapeRuleProgram

/-! Exact number of generated pre-clauses at every layer, and a constant
clause-width bound for a fixed source machine. -/
namespace Paper7.WordSimulation.MultiTape.Rules
variable {X : Type} {m u q k B N T O : ℕ}

theorem loop_exact (n : ℕ) (f : Fin n→List X) (U : ℕ) (eq : ∀i,(f i).length=U) : (loop n f).length=n*U := by
  simp [loop,List.length_flatMap,eq]

theorem each_exact {J : Type} {n : ℕ} (e : J≃Fin n) (f : J→List X) (U : ℕ) (eq : ∀i,(f i).length=U) :
    (each e f).length=n*U := loop_exact _ _ _ (fun i=>eq (e.symm i))

def clockCount (q k B N : ℕ) := k*(N*B)+2^(q+k*B)*(q+k*B+k*3)+q+k*(N*(3*N))+k*(N*(B*2))

theorem clock_count (M : Machine q k B) (p : Ports X q k B N) : (clockRules M p).length=clockCount q k B N := by
  simp [clockRules,readRules,commandRules,controlRules,headRules,dataRules,clockCount,each,loop,List.length_flatMap]
  ring

theorem clock_guards (M : Machine q k B) (p : Ports X q k B N) :
    ∀r∈clockRules M p,r.guards.length≤q+k*B+2 := by
  simp [clockRules,List.mem_append,or_imp,forall_and,readRules,commandRules,controlRules,headRules,dataRules,
    loop_all,each_all,keyGuard]

def programCount (q k B N T O : ℕ) := (q+(k*N+(k*N)*B))+T*clockCount q k B N+O

theorem program_count (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) :
    (program M S T port).length=programCount q k B (windowSize u T) T O := by
  simp only [program,List.length_append,initRules,outputRules,programCount,loop_exact,each_exact,clock_count,
    List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]

theorem program_guards (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) :
    ∀r∈program M S T port,r.guards.length≤q+k*B+2 := by
  simp only [program,List.mem_append,or_imp,forall_and,initRules,outputRules,loop_all,each_all,
    List.mem_singleton,forall_eq,List.length_nil,Nat.zero_le,implies_true,true_and,and_true]
  exact fun t=>clock_guards M (clockPort t)

theorem compile_width (U : ℕ) (rs : List (Rule X)) (guard : ∀r∈rs,r.guards.length≤U) :
    ∀d∈compile rs,d.length≤U+2 := by
  intro d hd
  obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp hd
  have w := guard r hr
  obtain ⟨g,o,s⟩ := r
  change g.length≤U at w
  cases s with
  | inl j =>
    simp only [compileRule,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl <;> simp [implication] <;> omega
  | inr b =>
    obtain rfl := List.mem_singleton.mp inside
    simp [implication]
    omega

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.program_count
#print axioms Paper7.WordSimulation.MultiTape.Rules.compile_width
