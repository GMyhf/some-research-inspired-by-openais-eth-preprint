import Paper7.WordMultiTapeRuleSize

/-! Deterministic generation of a concrete tableau witness by forward
propagation. Unknown values are represented explicitly. A rule is executed
only after every guard and its copied source are known. -/
namespace Paper7.WordSimulation.MultiTape.Rules
variable {X : Type} [DecidableEq X]

abbrev Contents (X : Type) := X→Option Bool
def Sound (s : Contents X) (v : X→Bool) := ∀i b,s i=some b → v i=b
def Grows (s t : Contents X) := ∀i b,s i=some b → t i=some b

def readSource (s : Contents X) : Source X→Option Bool := Sum.elim s some

def ready (s : Contents X) (r : Rule X) : Option Bool :=
  if r.guards.all (fun l=>s l.1=some l.2) then readSource s r.source else none

omit [DecidableEq X] in
theorem ready_iff (s : Contents X) (r : Rule X) (b : Bool) :
    ready s r=some b ↔ (∀l∈r.guards,s l.1=some l.2) ∧ readSource s r.source=some b := by
  simp [ready,List.all_eq_true,ite_eq_iff]

omit [DecidableEq X] in
theorem grows_trans {s t u : Contents X} (a : Grows s t) (b : Grows t u) : Grows s u :=
  fun i v h=>b i v (a i v h)

omit [DecidableEq X] in
theorem grow_ready {s t : Contents X} (ext : Grows s t) (r : Rule X) (b : Bool) (h : ready s r=some b) :
    ready t r=some b := by
  obtain ⟨guards,src⟩ := (ready_iff _ _ _).mp h
  apply (ready_iff _ _ _).mpr
  refine ⟨fun l hl=>ext _ _ (guards l hl),?_⟩
  cases eq : r.source with
  | inl i => rw [eq] at src;exact ext i b src
  | inr bit => simpa [eq,readSource] using src

def writeRule (s : Contents X) (r : Rule X) : Contents X :=
  match ready s r with | some b=>Function.update s r.target (some b) | none=>s

theorem write_valid (s : Contents X) (r : Rule X) (v : X→Bool) (ok : Sound s v) (law : Good v r) :
    Sound (writeRule s r) v ∧ Grows s (writeRule s r) := by
  cases res : ready s r with
  | none => exact ⟨by simpa [writeRule,res] using ok,by intro i b h;simpa [writeRule,res] using h⟩
  | some b =>
    obtain ⟨guards,src⟩ := (ready_iff _ _ _).mp res
    have yes := law (fun l mem=>ok _ _ (guards l mem))
    have out : v r.target=b := yes.trans (by
      cases eq : r.source with
      | inl i => rw [eq] at src;exact ok i b src
      | inr bit => simpa [eq,value,readSource] using src)
    constructor <;> intro i val h
    · by_cases e : i=r.target
      · subst i
        simp only [writeRule,res,Function.update_self,Option.some.injEq] at h
        exact out.trans h
      · exact ok _ _ (by simpa [writeRule,res,Function.update_of_ne e] using h)
    · by_cases e : i=r.target
      · subst i
        simp only [writeRule,res,Function.update_self,Option.some.injEq]
        exact out.symm.trans (ok _ _ h)
      · simpa [writeRule,res,Function.update_of_ne e] using h

def pass (s : Contents X) : List (Rule X)→Contents X
  | []=>s
  | r::rs=>pass (writeRule s r) rs

theorem pass_valid (s : Contents X) (rs : List (Rule X)) (v : X→Bool) (ok : Sound s v)
    (laws : ∀r∈rs,Good v r) : Sound (pass s rs) v ∧ Grows s (pass s rs) := by
  induction rs generalizing s with
  | nil => exact ⟨ok,fun _ _ h=>h⟩
  | cons r rs ih =>
    obtain ⟨sound,ext⟩ := write_valid s r v ok (laws r List.mem_cons_self)
    obtain ⟨after_,more⟩ := ih (writeRule s r) sound (fun a h=>laws a (List.mem_cons_of_mem _ h))
    exact ⟨after_,grows_trans ext more⟩

theorem pass_writes (s : Contents X) (rs : List (Rule X)) (v : X→Bool) (ok : Sound s v)
    (laws : ∀r∈rs,Good v r) (r : Rule X) (member : r∈rs) (b : Bool) (can : ready s r=some b) :
    pass s rs r.target=some b := by
  induction rs generalizing s with
  | nil => simp at member
  | cons a rs ih =>
    obtain ⟨sound,ext⟩ := write_valid s a v ok (laws a List.mem_cons_self)
    have laws' := fun y h=>laws y (List.mem_cons_of_mem a h)
    rcases List.mem_cons.mp member with eq|inside
    · subst a
      exact (pass_valid _ rs v sound laws').2 _ _ (by simp [writeRule,can])
    · exact ih (writeRule s a) sound laws' inside (grow_ready ext r b can)

def rounds (s : Contents X) (rs : List (Rule X)) : ℕ→Contents X
  | 0=>s
  | n+1=>pass (rounds s rs n) rs

theorem rounds_valid (s : Contents X) (rs : List (Rule X)) (v : X→Bool) (ok : Sound s v)
    (laws : ∀r∈rs,Good v r) (n : ℕ) : Sound (rounds s rs n) v ∧ Grows s (rounds s rs n) := by
  induction n with
  | zero=>exact ⟨ok,fun _ _ h=>h⟩
  | succ n ih =>
    have h := pass_valid _ _ _ ih.1 laws
    exact ⟨h.1,grows_trans ih.2 h.2⟩

def Dependencies (r : Rule X) (P : X→Prop) := (∀ l∈r.guards,P l.1) ∧ r.source.elim P (fun _=>True)

def Enables (v : X→Bool) (r : Rule X) := ∀l∈r.guards,v l.1=l.2

def Produced (s : Contents X) (rs : List (Rule X)) (v : X→Bool) (rank : X→ℕ) (j : X) :=
  s j=some (v j) ∨ ∃r∈rs,r.target=j ∧ Enables v r ∧ Dependencies r (fun i=>rank i<rank j)

theorem fill (s : Contents X) (rs : List (Rule X)) (v : X→Bool) (rank : X→ℕ) (ok : Sound s v)
    (laws : ∀r∈rs,Good v r) (produces : ∀j,Produced s rs v rank j) (n : ℕ) :
    ∀j,rank j<n → rounds s rs n j=some (v j) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    intro j rankj
    rcases produces j with init|⟨r,mem,out,en,deps⟩
    · exact (rounds_valid s rs v ok laws _).2 _ _ init
    · have A : ∀p,rank p<rank j → rounds s rs n p=some (v p) := fun p h=>ih p (by omega)
      have src : readSource (rounds s rs n) r.source=some (value v r.source) := by
        obtain ⟨_,source⟩:=deps
        cases eq : r.source with
        | inl z => rw [eq] at source;exact A z source
        | inr b => rfl
      have actual : v r.target=value v r.source := laws r mem en
      have known := (ready_iff (rounds s rs n) r (value v r.source)).mpr ⟨fun l h=>(A l.1 (deps.1 l h)).trans (congrArg some (en l h)),src⟩
      have written := pass_writes _ rs v (rounds_valid s rs v ok laws n).1 laws r mem _ known
      rw [←actual,out] at written
      exact written

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.fill
