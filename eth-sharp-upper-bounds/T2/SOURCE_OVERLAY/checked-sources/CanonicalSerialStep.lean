import CanonicalUncons
import CanonicalLoop

namespace SharpUpper.Canonical.Loop
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical.Physical.CPCursor

def stateWord (enc : α → Word) (l : List α) (acc : Word) : Word :=
  pair (encodeList enc l) acc

def advance (v : α → Word) (s : List α × Word) : List α × Word :=
  match s.1 with
  | [] => s
  | a::l => (l,s.2 ++ pair (v a) [])

theorem Computes.selectEmpty {α : Type} {s a y z : α → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) :=
  (test.both (yes.both no)).then_ (if_empty_file a y z).computes

def headTag (l : List α) : Bool := !l.isEmpty
def bodyAfterTag (enc : α → Word) (s : List α) : Word :=
  match s with
  | [] => []
  | x::xs => frame (enc x) ++ encodeList enc xs

theorem tag_exact (enc : α → Word) (l : List α) :
    encodeList enc l = headTag l :: bodyAfterTag enc l := by cases l <;> rfl

/-- A real loop callback: a zero-row terminal step sets true, an occupied
record emits its transformed payload once and advances to the remaining list.
The default value is used only to make all auxiliary callback reads legal at the
empty sentinel; its transformed value is discarded on that branch. -/
theorem serial_step {α : Type} (default : α) (enc v : α → Word)
    (value : Computes enc v) :
    Computes (fun s : List α × Word => false::stateWord enc s.1 s.2)
      (fun s => s.1.isEmpty :: stateWord enc (advance v s).1 (advance v s).2) := by
  let input := fun s : List α × Word => false::stateWord enc s.1 s.2
  have both0 : Prints input (fun s => pair (encodeList enc s.1) s.2) :=
    dropOne (fun _ : List α × Word => false) (fun s=>stateWord enc s.1 s.2)
  have bf := both0.first
  have ac := both0.second
  have remainder : Prints input (fun s => bodyAfterTag enc s.1) := by
    obtain ⟨D,o,f,C,e,clk,h⟩ := dropOne (fun s : List α × Word => headTag s.1)
      (fun s => bodyAfterTag enc s.1)
    apply bf.then_ (show Prints (fun s : List α × Word => encodeList enc s.1)
        (fun s => bodyAfterTag enc s.1) from ?_)
    exact ⟨D,o,f,C,e,clk,by intro s; change f (Paper7.CircuitLanguages.Fields.word (encodeList enc s.1)) = _; rw [tag_exact]; exact h s⟩
  have rawH := remainder.then_ (escapedHead.prints.reindex (fun s : List α × Word => bodyAfterTag enc s.1))
  have rawT := remainder.then_ (escapedTail.prints.reindex (fun s : List α × Word => bodyAfterTag enc s.1))
  have hv : Prints input (fun s => enc (s.1.headD default)) := by
    apply (remainder.ifEmpty (constant input (enc default)) rawH).congr
    rintro ⟨l,acc⟩
    cases l with
    | nil => rfl
    | cons a l =>
      have pos : (bodyAfterTag enc (a::l)).length ≠ 0 := by
        simp [bodyAfterTag,frame_length]
      change (if (bodyAfterTag enc (a::l)).length=0 then enc default else
        escapedHead.result .tag (bodyAfterTag enc (a::l))) = enc a
      rw [if_neg pos]
      exact head_exact (enc a) (encodeList enc l)
  have tv : Prints input (fun s => encodeList enc s.1.tail) := by
    apply (remainder.ifEmpty (constant input [false]) rawT).congr
    rintro ⟨l,acc⟩
    cases l with
    | nil => rfl
    | cons a l =>
      have pos : (bodyAfterTag enc (a::l)).length ≠ 0 := by
        simp [bodyAfterTag,frame_length]
      change (if (bodyAfterTag enc (a::l)).length=0 then [false] else
        escapedTail.result .tag (bodyAfterTag enc (a::l))) = encodeList enc l
      rw [if_neg pos]
      exact tail_exact (enc a) (encodeList enc l)
  have ack : Prints input (fun s => [s.1.isEmpty]) := by
    apply (remainder.ifEmpty (constant input [true]) (constant input [false])).congr
    rintro ⟨l,acc⟩
    cases l with
    | nil => rfl
    | cons a l => simp [bodyAfterTag,frame_length]
  have vv := hv.computes.then_ (value.reindex (fun s : List α × Word => s.1.headD default))
  have vvrec := vv.both (constant input []).computes
  have nextAcc0 := ac.computes.append vvrec
  have nextAcc : Computes input (fun s => (advance v s).2) := by
    apply (Computes.selectEmpty remainder.computes ac.computes nextAcc0).congr
    rintro ⟨l,acc⟩
    cases l with
    | nil => rfl
    | cons a l => simp [bodyAfterTag,frame_length,advance]; rfl
  have nextState := tv.computes.both nextAcc
  exact (ack.computes.append nextState).congr (by rintro ⟨l,acc⟩; cases l <;> rfl)

#print axioms serial_step
end SharpUpper.Canonical.Loop
