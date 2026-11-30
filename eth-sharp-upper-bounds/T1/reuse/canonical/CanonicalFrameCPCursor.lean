import CanonicalFrameMachine
import Paper7.WordMultiTapeCursorHalt

/-! Binding to CP74's actual finite table compiler. No interface reads the
physical input out of band: cursor location determines all subsequent reads. -/
namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.Streaming (Alphabet sym)

private def putMode (q : Mode) : Fin 2 → Bool :=
  fun i => match q with
  | .tag => false
  | .payload => decide (i = 0)
  | .done => decide (i = 1)
  | .reject => true

private def readMode (a : Fin 2 → Bool) : Mode :=
  match a 0, a 1 with
  | false, false => .tag
  | true, false => .payload
  | false, true => .done
  | true, true => .reject

def modes : Alphabet Mode 2 :=
  ⟨putMode, readMode, by intro q; cases q <;> rfl⟩

private def putLetter (s : Option Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then s.isSome else s.getD false

private def readLetter (a : Fin 2 → Bool) : Option Bool :=
  if a 0 then some (a 1) else none

def letters : Alphabet (Option Bool) 2 :=
  ⟨putLetter, readLetter, by intro s; cases s <;> rfl⟩

def driver : Cursors.Driver Mode (Option Bool) (Option Bool) 2 1 2 where
  register := modes
  letter := letters
  output := putLetter
  blank := none
  transition q x :=
    match q, x 0 with
    | .tag, some false => ⟨.done, fun _ => 2, none⟩
    | .tag, some true => ⟨.payload, fun _ => 2, none⟩
    | .payload, some b => ⟨.tag, fun _ => 2, some (some b)⟩
    | .tag, none | .payload, none => ⟨.reject, fun _ => 1, none⟩
    | _, _ => ⟨q, fun _ => 1, none⟩

def stop (q : Mode) (_ : Fin 1 → Option Bool) : Bool :=
  q == .done || q == .reject

def tm := Cursors.haltMachine driver stop

def tape (bits : Word) : Fin 1 → Int → Option Bool := fun _ z =>
  if z < 0 then none else bits[z.toNat]?

def config (bits : Word) (idx : Nat) (st : State) : Config 2 2 2 :=
  Cursors.frame driver (tape bits)
    ⟨st.mode, fun _ => idx, (st.reversed.reverse).map some⟩

private theorem boundary_bit (pre xs : Word) (b : Bool) :
    (pre ++ b :: xs)[pre.length]? = some b := by simp

/-- One actual table transition on a present input bit matches the decoder.
The caller retains its read-only input tape and can inspect the new cursor. -/
theorem exact_step (pre xs rev : Word) (b : Bool) (q : Mode)
    (active : q = .tag ∨ q = .payload) :
    Paper7.WordSimulation.MultiTape.step tm (config (pre ++ b :: xs) pre.length ⟨q, b :: xs, rev⟩) =
      config (pre ++ b :: xs) (pre.length+1) (Physical.step ⟨q, b :: xs, rev⟩) := by
  rcases active with rfl | rfl
  · have seen : (fun i : Fin 1 => tape (pre ++ b :: xs) i pre.length) = fun _ => some b := by
      funext i
      simp [tape]
    rw [show tm = Cursors.haltMachine driver stop from rfl]
    unfold config
    rw [Cursors.active_one driver stop _ _ (by rfl)]
    rw [seen]
    cases b <;> simp [driver, Cursors.advance, Physical.step] <;> rfl
  · have seen : (fun i : Fin 1 => tape (pre ++ b :: xs) i pre.length) = fun _ => some b := by
      funext i
      simp [tape]
    rw [show tm = Cursors.haltMachine driver stop from rfl]
    unfold config
    rw [Cursors.active_one driver stop _ _ (by rfl)]
    rw [seen]
    simp only [driver, Cursors.advance, Physical.step, List.reverse_cons, List.map_append, List.map_singleton]
    rfl

theorem consume_frame (pre w tail rev : Word) :
    Paper7.WordSimulation.MultiTape.run tm
      (config (pre ++ (frame w ++ tail)) pre.length ⟨.tag, frame w ++ tail, rev⟩)
      (2*w.length+1) =
    config (pre ++ (frame w ++ tail)) (pre.length+(frame w).length)
      ⟨.done, tail, w.reverse ++ rev⟩ := by
  induction w generalizing pre rev with
  | nil =>
    have h := exact_step pre tail rev false .tag (Or.inl rfl)
    simpa [frame, Physical.step, Paper7.WordSimulation.MultiTape.run] using h
  | cons b bs ih =>
    let suffix := frame bs ++ tail
    let pre' := pre ++ [true]
    let pre'' := pre' ++ [b]
    have step1 := exact_step pre (b :: suffix) rev true .tag (Or.inl rfl)
    have step2 := exact_step pre' suffix rev b .payload (Or.inr rfl)
    have eqBits : pre ++ (frame (b::bs) ++ tail) = pre'' ++ suffix := by
      simp [pre'', pre', suffix, frame, List.append_assoc]
    have eqHead : pre'.length = pre.length+1 := by simp [pre']
    have eqHead₂ : pre''.length = pre.length+2 := by simp [pre'', pre']
    let C := config (pre ++ (frame (b::bs) ++ tail)) pre.length ⟨.tag,frame (b::bs) ++ tail,rev⟩
    have eFirst :
        Paper7.WordSimulation.MultiTape.run tm C 2 =
          config (pre'' ++ suffix) pre''.length ⟨.tag, suffix, b::rev⟩ := by
      change Paper7.WordSimulation.MultiTape.step tm (Paper7.WordSimulation.MultiTape.step tm C) = _
      dsimp [C]
      simp only [frame, List.cons_append] at *
      rw [step1]
      have word₁ : pre ++ true :: b :: suffix = pre' ++ b :: suffix := by simp [pre', List.append_assoc]
      rw [word₁, ← eqHead]
      change Paper7.WordSimulation.MultiTape.step tm
        (config (pre' ++ b::suffix) pre'.length ⟨.payload,b::suffix,rev⟩) = _
      rw [step2]
      simp only [Physical.step, pre'', List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    have timeEq : 2*(b::bs).length+1 = 2+(2*bs.length+1) := by simp; omega
    change Paper7.WordSimulation.MultiTape.run tm C _ = _
    rw [timeEq, Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add, eFirst]
    rw [show suffix = frame bs ++ tail from rfl, ih pre'' (b::rev)]
    rw [eqBits]
    congr 1
    · simp [eqHead₂, frame, frame_length]; omega
    · simp [List.reverse_cons, List.append_assoc]

#print axioms consume_frame

theorem stops_after_frame (pre w tail rev : Word) :
    let initial := config (pre ++ (frame w ++ tail)) pre.length ⟨.tag, frame w ++ tail, rev⟩
    let final := Paper7.WordSimulation.MultiTape.run tm initial (2*w.length+1)
    tm.table[code (read final)] = none := by
  dsimp only
  rw [consume_frame]
  exact Cursors.inactive driver stop _ _ rfl

theorem prefix_tape_bound (pre w tail rev : Word) (t : Nat) (ht : t ≤ 2*w.length+1)
    (i : Fin 2) :
    let initial := config (pre ++ (frame w ++ tail)) pre.length ⟨.tag, frame w ++ tail, rev⟩
    let head := (Paper7.WordSimulation.MultiTape.run tm initial t).head i
    initial.head i - ((2*w.length+1 : Nat):Int) ≤ head ∧
      head ≤ initial.head i + ((2*w.length+1 : Nat):Int) := by
  dsimp only
  have h := reach tm (config (pre ++ (frame w ++ tail)) pre.length ⟨.tag, frame w ++ tail, rev⟩) t i
  have b : (t:Int) ≤ ((2*w.length+1 : Nat):Int) := by exact_mod_cast ht
  exact ⟨by omega,by omega⟩

#print axioms stops_after_frame
#print axioms prefix_tape_bound

#print axioms exact_step
end SharpUpper.Canonical.Physical.CPCursor



