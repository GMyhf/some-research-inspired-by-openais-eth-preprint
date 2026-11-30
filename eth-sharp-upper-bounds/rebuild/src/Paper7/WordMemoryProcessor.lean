import Paper7.WordMemoryInputCircuit

/-! Couple the checked memory array to explicit processor issue and transition
circuits. The witness predicts only read responses. Nonread slots require
their response word to be zero, so complete responses are uniquely forced. -/
namespace Paper7.WordSimulation.PackedLog
open Arithmetic

abbrev State (s : ℕ) := Fin s → Bool
abbrev Memory (b B : ℕ) := Fin (2^b) → BitVec B

structure Processor (s b B : ℕ) where
  issue : Block (Fin s) (SourcePin b B)
  advance : Block (Fin s ⊕ Fin B) (Fin s)

def isRead {b B : ℕ} (p : Option (Access b B)) : Bool :=
  match p with | none => false | some a => !a.write

def posted {b B : ℕ} (p : Option (Access b B)) (r : BitVec B) : Option (Access b B) :=
  p.map (fun a => if a.write then a else {a with word := r})

def response {b B : ℕ} (mem : Memory b B) (p : Option (Access b B)) : BitVec B :=
  match p with | none => 0 | some a => if a.write then 0 else mem a.address

def afterWrite {b B : ℕ} (mem : Memory b B) (p : Option (Access b B)) : Memory b B :=
  match p with | none => mem | some a => if a.write then Function.update mem a.address a.word else mem

def next {s b B : ℕ} (c : Processor s b B) (v : State s) (reply : BitVec B) :=
  c.advance.run (Sum.elim v (bits reply))

def portAction {s b B : ℕ} (c : Processor s b B) (v : State s) := rawAction (c.issue.run v)

def checked (p : Option (Access b B)) (r : BitVec B) : Bool := isRead p || decide (r=0)

structure Trace (s b B : ℕ) where
  finalState : State s
  rows : List (Option (Access b B))
  clean : Bool

def predicted (c : Processor s b B) (v : State s) : List (BitVec B) → Trace s b B
  | [] => ⟨v,[],true⟩
  | r::rs =>
    let p := portAction c v
    let tail := predicted c (next c v r) rs
    ⟨tail.finalState,posted p r :: tail.rows,checked p r && tail.clean⟩

structure Execution (s B : ℕ) where
  finalState : State s
  replies : List (BitVec B)

def execute (c : Processor s b B) (v : State s) (mem : Memory b B) : ℕ → Execution s B
  | 0 => ⟨v,[]⟩
  | n+1 =>
    let p := portAction c v
    let r := response mem p
    let tail := execute c (next c v r) (afterWrite mem p) n
    ⟨tail.finalState,r::tail.replies⟩

theorem replies_length (c : Processor s b B) (v : State s) (mem : Memory b B) (n : ℕ) :
    (execute c v mem n).replies.length = n := by
  induction n generalizing v mem with
  | zero => rfl
  | succ n ih => simp [execute,ih]

theorem checked_cons {b B : ℕ} (mem : Memory b B) (p : Option (Access b B)) (r : BitVec B)
    (clean : Bool) (tail : List (Option (Access b B))) :
    ((checked p r && clean) && ordinary mem (posted p r::tail)) =
      (decide (r = response mem p) && (clean && ordinary (afterWrite mem p) tail)) := by
  cases p with
  | none => simp [checked,isRead,posted,ordinary,response,afterWrite,Bool.and_assoc]
  | some a =>
    cases flag : a.write
    · by_cases equal : r = mem a.address
      · subst r
        simp [checked,isRead,posted,response,afterWrite,flag,ordinary,Function.update_eq_self]
      · simp [checked,isRead,posted,response,afterWrite,flag,ordinary,equal]
    · simp [checked,isRead,posted,response,afterWrite,flag,ordinary,Bool.and_assoc]

theorem predicted_unique (c : Processor s b B) (v : State s) (mem : Memory b B) (rs : List (BitVec B)) :
    let t := predicted c v rs
    ((t.clean && ordinary mem t.rows) = true) ↔ rs = (execute c v mem rs.length).replies := by
  induction rs generalizing v mem with
  | nil => simp [predicted,ordinary,execute]
  | cons r rs ih =>
    change ((checked _ r && _) && ordinary mem (posted _ r :: _)) = true ↔ _
    rw [checked_cons,Bool.and_eq_true,decide_eq_true_eq]
    simp only [List.length_cons,execute,List.cons.injEq]
    constructor
    · rintro ⟨head,tail⟩
      exact ⟨head,head ▸ (ih _ _).mp tail⟩
    · rintro ⟨head,tail⟩
      subst r
      exact ⟨rfl,(ih _ _).mpr tail⟩

theorem output_of_execution (c : Processor s b B) (v : State s) (mem : Memory b B) (q : ℕ) :
    (predicted c v (execute c v mem q).replies).finalState = (execute c v mem q).finalState := by
  induction q generalizing v mem with
  | zero => rfl
  | succ q ih => exact ih _ _

theorem complete_witness (c : Processor s b B) (v : State s) (mem : Memory b B) (q : ℕ) :
    ∃! rs : List (BitVec B), rs.length=q ∧
      (predicted c v rs).clean = true ∧ ordinary mem (predicted c v rs).rows = true := by
  let rs := (execute c v mem q).replies
  have len : rs.length=q := replies_length .. 
  have legal := (predicted_unique c v mem rs).mpr (len ▸ rfl)
  rw [Bool.and_eq_true] at legal
  refine ⟨rs,⟨len,legal⟩,?_⟩
  rintro other ⟨length,h1,h2⟩
  have eq := (predicted_unique c v mem other).mp (by simp [h1,h2])
  simpa [length,rs] using eq

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.complete_witness
#print axioms Paper7.WordSimulation.PackedLog.output_of_execution
