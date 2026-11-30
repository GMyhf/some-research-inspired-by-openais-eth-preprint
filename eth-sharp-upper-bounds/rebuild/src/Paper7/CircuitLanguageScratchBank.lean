import Paper7.CircuitLanguagePhysicalControl

/-! Each scratch tape carries a synchronized binary mark tape. Its
marked cells form one interval containing every nonblank data cell.
Ordinary simulation extends the interval at each genuinely visited
head. After delivery of an output the interval can therefore be
erased without a bound or an end marker supplied as advice. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch
open WordSimulation.MultiTape FiniteControl Relativized.Counter
variable {k q : ℕ}

abbrev TapeId (k : ℕ) := Fin 2 ⊕ (Fin k ⊕ Fin k)
def layout (k : ℕ) : TapeId k ≃ Fin (2+(k+k)) :=
  ((Equiv.refl (Fin 2)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def src : TapeId k := .inl 0
def dst : TapeId k := .inl 1
def work (i : Fin k) : TapeId k := .inr (.inl i)
def mark (i : Fin k) : TapeId k := .inr (.inr i)
def choose (x y : α) (f g : Fin k→α) : TapeId k→α :=
  Sum.elim (fun i=>if i=0 then x else y) (Sum.elim f g)
def markBit (l r z : ℤ) := decide (l≤z ∧ z≤r)
structure Extent (k : ℕ) where
  left : Fin k→ℤ
  right : Fin k→ℤ

def single (h : Fin k→ℤ) : Extent k := ⟨h,h⟩
def expand (E : Extent k) (h : Fin k→ℤ) : Extent k :=
  ⟨fun i=>min (E.left i) (h i),fun i=>max (E.right i) (h i)⟩

def Covers (B : Store (Fin k)) (E : Extent k) : Prop :=
  (∀i,E.left i≤B.head i ∧ B.head i≤E.right i) ∧
  ∀i z b,(z<E.left i ∨ E.right i<z)→B.tape i z b=false

def fill (external : Store (Fin 2)) (B : Store (Fin k)) (E : Extent k) : Store (TapeId k) :=
  ⟨Sum.elim external.head (Sum.elim B.head B.head),Sum.elim external.tape (Sum.elim B.tape (fun i z _=>markBit (E.left i) (E.right i) z))⟩
def memory (C : Config q k 2) : Store (Fin k) := ⟨C.head,C.tape⟩
def slide (base : Fin k→ℤ) (C : Config q k 2) : Config q k 2 :=
  ⟨C.register,fun i=>base i+C.head i,fun i z b=>C.tape i (z-base i) b⟩
theorem slide_read (o : Fin k→ℤ) (C : Config q k 2) : WordSimulation.MultiTape.read (slide o C)=WordSimulation.MultiTape.read C := by
  funext j;cases j with
  | inl i=>rfl
  | inr d=>simp [WordSimulation.MultiTape.read,slide]

theorem slide_action (o : Fin k→ℤ) (a : Action q k 2) (C : Config q k 2) :
    applyAction a (slide o C)=slide o (applyAction a C) := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext i;simp [applyAction,slide,add_assoc]
  · funext i z b
    have e : z=o i+C.head i ↔ z-o i=C.head i := by omega
    simp [applyAction,slide,e]

theorem slide_run (o : Fin k→ℤ) (M : WordSimulation.MultiTape.Machine q k 2) (C : Config q k 2) (t : ℕ) :
    run M (slide o C) t=slide o (run M C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,step,slide_read,slide_action,run,step]

theorem mark_extend (l r p z : ℤ) (nearL : l-1≤p) (nearR : p≤r+1) :
    (if z=p then true else markBit l r z)=markBit (min l p) (max r p) z := by
  by_cases eq : z=p
  · subst z;simp [markBit]
  · simp only [if_neg eq,markBit,decide_eq_decide,min_le_iff,le_max_iff]
    omega

theorem covered {C : Config q k 2} {E : Extent k} (h : Covers (memory C) E) (a : Action q k 2) :
    Covers (memory (applyAction a C)) (expand E (applyAction a C).head) := by
  constructor
  · intro i;exact ⟨min_le_right _ _,le_max_right _ _⟩
  · intro i z b outside
    have outside' : z<E.left i ∨ E.right i<z := by
      change z<min _ _ ∨ max _ _<z at outside
      rcases outside with h|h
      · exact Or.inl (h.trans_le (min_le_left ..))
      · exact Or.inr ((le_max_left ..).trans_lt h)
    have neq : z≠C.head i := by have bounds:=h.1 i;change E.left i≤C.head i ∧ C.head i≤E.right i at bounds;omega
    simp only [memory,applyAction,if_neg neq]
    exact h.2 i z b outside'

theorem head_near {C : Config q k 2} {E : Extent k} (h : Covers (memory C) E) (a : Action q k 2) (i : Fin k) :
    E.left i-1≤(applyAction a C).head i ∧ (applyAction a C).head i≤E.right i+1 := by
  have b:=h.1 i
  change E.left i≤C.head i ∧ C.head i≤E.right i at b
  simp only [applyAction,displacement]
  split <;> (try split) <;> omega

end Paper7.CircuitLanguages.Preparation.Scratch
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.covered
