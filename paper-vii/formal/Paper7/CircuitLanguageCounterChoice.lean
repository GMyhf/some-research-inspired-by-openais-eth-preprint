import Paper7.CircuitLanguageCounterLoop

/-! Input-dependent branches and individual physical register/input
edits. Both branches are finite code stored once in the transition
table; their selection costs one ordinary step. -/
namespace Paper7.CircuitLanguages.Preparation.Control
open Relativized Counter

def yesPC (q : ℕ) (i : Fin p) := Fin.natAdd 1 (i.castAdd q)
def noPC (p : ℕ) (i : Fin q) := Fin.natAdd 1 (Fin.natAdd p i)

def branching (g : Snap r→Bool) (yes : Code r p) (no : Code r q) : Code r (1+(p+q)) :=
  ⟨top _,top _,fun pc sn => Fin.addCases
    (fun _ => .move (idle (if g sn then yesPC q yes.first else noPC p no.first)))
    (Fin.addCases (fun i => route (yesPC q) (yes.fetch i sn)) (fun j => route (noPC p) (no.fetch j sn))) pc⟩

def choose (g : Snap r→Bool) (yes no : Piece r) : Piece r := Piece.ofCode (branching g yes.code no.code)

theorem routed (dest : Code r q) (src : Code r p) (f : Fin p→Fin q)
    (linked : ∀i sn,dest.fetch (f i) sn=route f (src.fetch i sn))
    (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) (n : ℕ) :
    steps dest x A (relabel f s) n=relabel f (steps src x A s n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (tick dest x A) ih).trans (map_tick f dest src x A _ (linked ..))

theorem choice_start (g : Snap r→Bool) (yes : Code r p) (no : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : Data r) :
    tick (branching g yes no) x A (s.atPC (top _))=
      s.atPC (if guardAt g x s then yesPC q yes.first else noPC p no.first) := by
  change tick _ x A _=s.atPC (if g (snapshot x (s.atPC (top (p+q)))) then _ else _)
  simp [tick,branching,top,idle,edit,Data.atPC,Move.nat,Move.int,Move.code,WordSimulation.MultiTape.displacement,emit]

theorem branch_end {dest : Code r q} {src : Code r p} (f : Fin p→Fin q)
    (linked : ∀i sn,dest.fetch (f i) sn=route f (src.fetch i sn)) (x : ReductionLanguages.Input) (A : Word→Bool)
    (s t : Data r) (first : tick dest x A (s.atPC dest.first)=relabel f (s.atPC src.first))
    (h : Runs (Piece.ofCode src) x A s t n) : Runs (Piece.ofCode dest) x A s t (1+n) := by
  obtain ⟨i,v,le,run,done⟩ := h
  refine ⟨f i,1+v,by omega,?_,?_⟩
  · rw [add_steps]
    simp only [steps]
    change steps dest x A (tick dest x A (s.atPC dest.first)) v=_
    rw [first,routed dest src f linked]
    exact congrArg (relabel f) run
  · change dest.fetch (f i) (snapshot x (t.atPC i))=.stop
    rw [linked]
    rw [show src.fetch i (snapshot x (t.atPC i))=.stop from done]
    rfl

theorem chosen_yes (g : Snap r→Bool) (yes no : Piece r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (s t : Data r) (passed : guardAt g x s=true) (h : Runs yes x A s t n) :
    Runs (choose g yes no) x A s t (1+n) := by
  apply branch_end (yesPC no.phases) _ x A s t _ h
  · intro i sn;simp [branching,yesPC]
  · have first := choice_start g yes.code no.code x A s
    rw [passed,if_pos rfl] at first
    exact first

theorem chosen_no (g : Snap r→Bool) (yes no : Piece r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (s t : Data r) (passed : guardAt g x s=false) (h : Runs no x A s t n) :
    Runs (choose g yes no) x A s t (1+n) := by
  apply branch_end (noPC yes.phases) _ x A s t _ h
  · intro i sn;simp [branching,noPC]
  · have first := choice_start g yes.code no.code x A s
    rw [passed,if_neg (by decide)] at first
    exact first

structure Micro (r : ℕ) where
  input : Move
  regs : Fin r→Move
  out : Option Bool

def single (s : Snap r→Micro r) : Code r 2 := ⟨0,1,fun pc sn =>
  if pc=0 then let m := s sn; .move ⟨1,m.input,m.regs,m.out⟩ else .stop⟩

def effect (op : Micro r) (d : Data r) : Data r :=
  ⟨op.input.int d.cursor,fun j => (op.regs j).nat (d.regs j),d.word++op.out.toList⟩

theorem actual (op : Snap r→Micro r) (x : ReductionLanguages.Input) (A : Word→Bool) (d : Data r) :
    Runs (Piece.ofCode (single op)) x A d (effect (op (snapshot x (d.atPC (0:Fin 2)))) d) 1 := by
  refine ⟨(1:Fin 2),1,le_rfl,?_,rfl⟩
  change tick (single op) x A (d.atPC 0)=_
  let m := op (snapshot x (d.atPC (0:Fin 2)))
  change edit (d.atPC 0) ⟨1,m.input,m.regs,m.out⟩=(effect m d).atPC 1
  cases h : m.out <;> simp [effect,edit,Data.atPC,emit,h]

end Paper7.CircuitLanguages.Preparation.Control
#print axioms Paper7.CircuitLanguages.Preparation.Control.chosen_yes
#print axioms Paper7.CircuitLanguages.Preparation.Control.actual
