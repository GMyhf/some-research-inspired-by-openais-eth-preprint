import Paper7.NativeScheduleMembershipDependence
import Paper7.NativeUniversalLegalityCertificates
import Paper7.NativeDfsFileArguments

/-! A forbidden high input and independent low literals carry the original
UNSAT lower bound. Both final records form a real Boolean circuit suffix:
load the one named high input; AND the two most recent registers. -/
namespace Paper7.NativeScheduleMembership
open AtomicProgram AtomicHistory AtomicCarry FinitePrecision
open NativeRecognition CircuitLanguages CircuitLanguages.Preparation NativeBoolean
open NativeDfsControl.Files
variable {I : Type} [DecidableEq I] [Fintype I] {w : I→ℕ}

inductive Gate | readHigh | andLast deriving DecidableEq

def Gate.byte : Gate→Bool | .readHigh=>false | .andLast=>true

def Gate.step (high : Bool) (bank : ℕ→Bool) (g : Gate) (k : ℕ) : Bool :=
  match k with
  | 0=>match g with | .readHigh=>high | .andLast=>bank 0 && bank 1
  | n+1=>bank n

structure GuardProgram where
  given : Description
  suffix : List Gate

def GuardProgram.file (q : GuardProgram) :=
  NativeDfsControl.Files.pair (CircuitFile q.given) (q.suffix.map Gate.byte)

def GuardProgram.run (q : GuardProgram) (low : Fin q.given.inputs→Bool) (high : Bool) : Bool :=
  (q.suffix.foldl (Gate.step high)
    (q.given.body.foldl CountCompiler.BooleanDAG.step (CountCompiler.BooleanDAG.inputs q.given.inputs low))) 0

def guarded (D : Description) : GuardProgram := ⟨D,[.readHigh,.andLast]⟩

theorem appended (D : Description) (x : Fin D.inputs→Bool) (h : Bool) :
    (guarded D).run x h=(h && CountCompiler.BooleanDAG.eval D.inputs D.body x) := rfl

def GuardProgram.value (q : GuardProgram) (low : Fin q.given.inputs↪Bit w) (high : Bit w)
    (x : Cube w) : FinitePrecision.Word 1 := bit (q.run (fun j=>decide (low j∈x)) (decide (high∈x)))

theorem guard_unsat (D : Description) (L : List ℕ) (c : ℕ) (low : Fin D.inputs↪Bit w)
    (present : ∀j,idx (low j)<L.sum+max 1 c) (h : Bit w) (forbidden : L.sum+max 1 c ≤ idx h) :
    Build w c Set.univ L 1 ((guarded D).value low h) ↔ unsat D := by
  constructor
  · intro yes z
    have dep := (one_bit ..).mp yes
    let X : Cube w := (Finset.univ.filter (fun j=>z j=true)).map low
    have apart (j : Fin D.inputs) : low j≠h := fun e=> (not_lt_of_ge forbidden) (e ▸ present j)
    have hz (j : Fin D.inputs) : decide (low j∈X)=z j := by simp [X]
    have no : h∉X := by
      intro hh
      obtain ⟨j,_,e⟩ := Finset.mem_map.mp hh
      exact apart j e
    have match_ : low_ L.sum c X=low_ L.sum c (insert h X) := by
      ext b
      by_cases isH : b=h
      · subst b;simp [low_,not_lt_of_ge forbidden]
      · simp [low_,isH]
    have answer := dep X (insert h X) match_
    have second : (fun j : Fin D.inputs=>decide (low j∈insert h X))=z := by
      funext j;simpa only [Finset.mem_insert,apart j,false_or] using hz j
    change bit ((guarded D).run _ _) = bit (R:=FinitePrecision.Word 1) ((guarded D).run _ _) at answer
    simp only [appended] at answer
    simp only [decide_eq_false no,Finset.mem_insert_self,decide_true,Bool.false_and,Bool.true_and] at answer
    have ans : (bit false : FinitePrecision.Word 1)=bit (CountCompiler.BooleanDAG.eval D.inputs D.body z) :=
      answer.trans (congrArg (fun f=>bit (R:=FinitePrecision.Word 1) (CountCompiler.BooleanDAG.eval D.inputs D.body f)) second)
    by_cases out : CountCompiler.BooleanDAG.eval D.inputs D.body z=true
    · have impossible : (0:FinitePrecision.Word 1)=1 := by simpa [out,bit] using ans
      exact False.elim ((by decide : (0:FinitePrecision.Word 1)≠1) impossible)
    · exact Bool.eq_false_iff.mpr out
  · intro zero
    apply (Build.const (w:=w) (c:=c) Set.univ L 1 (by decide) (0:FinitePrecision.Word 1)).agree
    intro x _
    simp [GuardProgram.value,appended,zero _,bit]

def sizes (n k : ℕ) : Fin n⊕Unit→ℕ | .inl _=>1 | .inr _=>k+1

def lowPort (n k : ℕ) : Fin n↪Bit (sizes n k) :=
  ⟨fun j=>⟨.inl j,⟨0,by change 0<1;decide⟩⟩,fun i j h=>Sum.inl.inj (congrArg Sigma.fst h)⟩

def highPort (n k : ℕ) : Bit (sizes n k) := ⟨.inr (),⟨k,Nat.lt_succ_self _⟩⟩

def GuardProgram.member_ (L : List ℕ) (c : ℕ) (q : GuardProgram) :=
  let k := L.sum+max 1 c
  Build (sizes q.given.inputs k) c Set.univ L 1
    (q.value (lowPort q.given.inputs k) (highPort q.given.inputs k))

theorem exact_guard (D : Description) (L : List ℕ) (c : ℕ) :
    (guarded D).member_ L c ↔ unsat D := by
  apply guard_unsat
  · intro j;change 0<L.sum+max 1 c;omega
  · exact le_rfl

theorem gate_file : Prints CircuitFile (GuardProgram.file ∘ guarded) :=
  (copy CircuitFile).both (constant CircuitFile [false,true])

theorem membership_hard (L : List ℕ) (c : ℕ) :
    Hard GuardProgram.file (GuardProgram.member_ L c) :=
  unsat_hard _ _ guarded gate_file (fun D _ _=>exact_guard D L c)

end Paper7.NativeScheduleMembership
