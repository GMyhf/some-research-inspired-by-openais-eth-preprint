import Paper7.WordMultiTapeClockTruth

/-! A uniform rectangular tableau relation on actual time, tape, slot and
transition fields, with explicit source and output ports. Its satisfying
assignment on every internal and output name is precisely direct execution. -/
namespace Paper7.WordSimulation.MultiTape.Rules
open DefinitionalCNF
variable {m u q k B N T O : ℕ}

inductive Var (m q k B N T O : ℕ) where
  | input (j : Fin m)
  | frame (t : Fin (T+1)) (p : Window q k B N)
  | symbol (t : Fin T) (p : Fin k×Fin B)
  | action (t : Fin T) (p : Answer q k B)
  | output (j : Fin O)

abbrev Wire := Var m q k B N T O

def clockPort (t : Fin T) : Ports (Var m q k B N T O) q k B N :=
  ⟨.frame t.castSucc,.frame t.succ,.symbol t,.action t⟩

def seedWire (s : Seed m) : Source (Var m q k B N T O) := Sum.map Var.input id s

def initRules (S : Start m u q k B) (N T O : ℕ) :=
  each (windowCode q k B N) (fun z=>[Rule.mk (X := Var m q k B N T O) [] (.frame 0 z) (seedWire (initialRef S (-(T:ℤ)) z))])

def outputRules (m T : ℕ) (port : Fin O→Window q k B N) :=
  loop O (fun i=>[Rule.mk (X := Var m q k B N T O) [] (.output i) (.inl (.frame (Fin.last T) (port i)))])

def program (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) :=
  initRules S (windowSize u T) T O ++ loop T (fun t=>clockRules M (clockPort t)) ++ outputRules m T port

def actual (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T))
    (x : Fin m→Bool) : Var m q k B (windowSize u T) T O→Bool
  | .input i => x i
  | .frame t z => pins (-(T:ℤ)) (run M (initial S x) t.val) z
  | .symbol t p => read (run M (initial S x) t.val) (.inr p)
  | .action t z => actionBits (result M (code (read (run M (initial S x) t.val)))) z
  | .output i => pins (-(T:ℤ)) (run M (initial S x) T) (port i)

theorem init_ok (S : Start m u q k B) (T : ℕ) (v : Var m q k B N T O→Bool) :
    (∀r∈initRules S N T O,Good v r) ↔ (v ∘ Var.frame 0=pins (-(T:ℤ)) (initial S (v ∘ Var.input))) := by
  simp only [initRules,each_all,List.mem_singleton,forall_eq,Good,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    forall_const,funext_iff,Function.comp_apply]
  apply forall_congr'
  intro z
  apply Iff.of_eq
  apply congrArg (fun b=>v (.frame 0 z)=b)
  rcases z with i|⟨j,i⟩|⟨⟨j,i⟩,h⟩
  · rfl
  · rfl
  · change value v (seedWire (initialCell S j _ h))=seedValue _ (initialCell S j _ h)
    cases initialCell S j (position (-(T:ℤ)) i) h <;> rfl

theorem output_ok (v : Var m q k B N T O→Bool) (port : Fin O→Window q k B N) :
    (∀r∈outputRules m T port,Good v r) ↔ ∀ i,v (.output i)=v (.frame (Fin.last T) (port i)) := by
  simp [outputRules,loop_all,Good,value]

theorem parts (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T))
    (v : Var m q k B (windowSize u T) T O→Bool) :
    Holds (compile (program M S T port)) v ↔
      v ∘ Var.frame 0=pins (-(T:ℤ)) (initial S (v ∘ Var.input)) ∧
      (∀ t r,r∈clockRules M (clockPort t) →Good v r) ∧ (∀ i,v (.output i)=v (.frame (Fin.last T) (port i))) := by
  rw [compiled]
  have join (A C : List (Rule (Var m q k B (windowSize u T) T O))) :
      (∀r∈A++C,Good v r) ↔ (∀r∈A,Good v r) ∧ (∀r∈C,Good v r) := by simp [List.mem_append,or_imp,forall_and]
  rw [program,join,join,init_ok,loop_all,output_ok,and_assoc]

theorem exact_program (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) (v : Var m q k B (windowSize u T) T O→Bool) :
    Holds (compile (program M S T port)) v ↔ v=actual M S T port (v ∘ Var.input) := by
  let x := v ∘ Var.input
  let o := -(T:ℤ)
  let C := fun t=>run M (initial S x) t
  rw [parts]
  constructor
  · rintro ⟨zero,clocks,out⟩
    have frame (t : ℕ) (ht : t≤T) : v ∘ Var.frame ⟨t,by omega⟩=pins o (C t) := by
      induction t with
      | zero => exact zero
      | succ t ih =>
        let i : Fin T := ⟨t,by omega⟩
        have old := ih (by omega)
        exact ((clock_truth M (clockPort i) v o (C t) old (window_visible M S x t T (by omega))).mp (clocks i)).2.2
    have row (t : Fin T) := (clock_truth M (clockPort t) v o (C t.val) (frame t t.isLt.le)
      (window_visible M S x t T t.isLt.le)).mp (clocks t)
    funext j
    cases j with
    | input => rfl
    | frame t z => exact congrFun (frame t (by omega)) z
    | symbol t z => exact congrFun (row t).1 (.inr z)
    | action t z => exact congrFun (row t).2.1 z
    | output i => exact (out i).trans (congrFun (frame T le_rfl) (port i))
  · intro all
    have eq (j) : v j=actual M S T port x j := congrFun all j
    refine ⟨funext (fun z=>eq (.frame 0 z)),?_,fun i=>(eq (.output i)).trans (eq (.frame (Fin.last T) (port i))).symm⟩
    intro t
    have old : v ∘ (clockPort t).old=pins o (C t.val) := funext (fun z=>eq (.frame t.castSucc z))
    apply (clock_truth M (clockPort t) v o (C t.val) old (window_visible M S x t T t.isLt.le)).mpr
    refine ⟨?_,funext (fun z=>eq (.action t z)),funext (fun z=>eq (.frame t.succ z))⟩
    funext z
    cases z with | inl i=>exact eq (.frame t.castSucc (.inl i)) | inr p=>exact eq (.symbol t p)

theorem unique_program (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :
    ∃! v : Var m q k B (windowSize u T) T O→Bool,
      v ∘ Var.input=x ∧ Holds (compile (program M S T port)) v := by
  refine ⟨actual M S T port x,⟨rfl,(exact_program ..).mpr rfl⟩,?_⟩
  intro v h
  exact ((exact_program ..).mp h.2).trans (congrArg (actual M S T port) h.1)

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.exact_program
#print axioms Paper7.WordSimulation.MultiTape.Rules.unique_program
