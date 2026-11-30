import Paper7.ReductionLanguageModel
import Paper7.WordMultiTapeRelation

namespace Paper7.ReductionLanguages
open WordSimulation.MultiTape

theorem config_ext {s t : Config q k B} (register : s.register=t.register)
    (head : s.head=t.head) (tape : s.tape=t.tape) : s=t := by
  cases s;cases t;cases register;cases head;cases tape;rfl

def HaltsWithin (D : Decider) (T : ℕ→ℕ) : Prop :=
  ∀x : Input,∃t,t≤T x.1 ∧ D.stopped (run D.machine (D.initial x) t)

def Accepts (D : Decider) (x : Input) : Prop :=
  ∃t,D.stopped (run D.machine (D.initial x) t) ∧
    (run D.machine (D.initial x) t).register D.accept=true

theorem terminal_equal (D : Decider) (s : Config D.q D.k 2) (t u : ℕ)
    (left : D.stopped (run D.machine s t)) (right : D.stopped (run D.machine s u)) :
    run D.machine s t=run D.machine s u := by
  rcases le_total t u with h|h
  · rw [←Nat.add_sub_of_le h,run_add,stopped_padding D _ left]
  · rw [←Nat.add_sub_of_le h,run_add,stopped_padding D _ right]

theorem accepts_clock (D : Decider) (T : ℕ→ℕ) (halts : HaltsWithin D T) :
    DecidesWithin D (Accepts D) T := by
  intro x
  obtain ⟨t,small,stop⟩:=halts x
  refine ⟨t,small,stop,?_⟩
  constructor
  · intro yes;exact ⟨t,stop,yes⟩
  · rintro ⟨u,other,yes⟩
    rw [terminal_equal D _ t u stop other]
    exact yes

structure Verifier where
  decider : Decider
  coefficient : ℕ
  degree : ℕ
  halts : HaltsWithin decider (fun N=>coefficient*(N+1)^degree)

def pair (x : Input) {w : ℕ} (y : Fin w→Bool) : Input :=
  ⟨(x.1+1)+(x.1+w),Fin.addCases (Fin.snoc (fun _ : Fin x.1=>true) false) (Fin.append x.2 y)⟩

def NP (L : Language) : Prop :=
  ∃V : Verifier,∃c d : ℕ,∀x : Input,
    L x↔∃y : Fin (c*(x.1+1)^d)→Bool,Accepts V.decider (pair x y)

def StrongNP : Prop := ∀L,NP L→Strong L
def WeakNP : Prop := ∀L,NP L→Weak L

theorem strongNP_weakNP : StrongNP→WeakNP := class_implication NP

def Verifier.time (V : Verifier) (x : Input) (w : ℕ) : ℕ :=
  V.coefficient*((x.1+1)+(x.1+w)+1)^V.degree

theorem Verifier.accepts (V : Verifier) (x : Input) {w : ℕ} (y : Fin w→Bool) :
    Accepts V.decider (pair x y)↔
      (run V.decider.machine (V.decider.initial (pair x y)) (V.time x w)).register V.decider.accept=true := by
  exact (clocked_answer V.decider (Accepts V.decider) _ (accepts_clock _ _ V.halts) (pair x y)).2.symm

def pairSeed (x : Input) (w : ℕ) : Fin ((x.1+1)+(x.1+w))→Seed w :=
  Fin.addCases (Fin.snoc (fun _ : Fin x.1=>.inr true) (.inr false))
    (Fin.append (fun i=>.inr (x.2 i)) Sum.inl)

theorem pairSeed_value (x : Input) {w : ℕ} (y : Fin w→Bool) :
    seedValue y ∘ pairSeed x w=(pair x y).2 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [pairSeed,pair,seedValue]
    · simp [pairSeed,pair,seedValue]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro j;simp [pairSeed,pair,seedValue]
    · intro j;simp [pairSeed,pair,seedValue]

def Verifier.source (V : Verifier) (x : Input) (w : ℕ) :
    Start w ((x.1+1)+(x.1+w)) V.decider.q V.decider.k 2 :=
  ⟨V.decider.control,fun _=>false,fun j i b=>
    if j.val=0 then if b.val=0 then pairSeed x w i else .inr true else .inr false⟩

theorem Verifier.initial (V : Verifier) (x : Input) {w : ℕ} (y : Fin w→Bool) :
    WordSimulation.MultiTape.initial (V.source x w) y=V.decider.initial (pair x y) := by
  apply config_ext
  · rfl
  · rfl
  · funext j z b
    simp only [WordSimulation.MultiTape.initial,Decider.initial,initialCell,pair]
    split_ifs with negative inside
    · rfl
    · by_cases first:j.val=0
      · by_cases digit:b=0
        · simpa [Verifier.source,Decider.inputStart,first,digit,seedValue] using
            congrFun (pairSeed_value x y) ⟨z.toNat,inside⟩
        · simp [Verifier.source,Decider.inputStart,first,digit,seedValue]
      · simp [Verifier.source,Decider.inputStart,first,seedValue]
    · rfl

#print axioms strongNP_weakNP
#print axioms Verifier.accepts
#print axioms Verifier.initial
end Paper7.ReductionLanguages
