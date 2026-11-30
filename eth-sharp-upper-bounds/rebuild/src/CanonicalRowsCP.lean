import CanonicalFrameCPCursor

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
set_option maxHeartbeats 2000000

def nativeGlyph (a : Option Bool) (i : Fin 2) : Bool :=
  if i = 1 then a.isSome else a.getD false

def nativeGlyphs : Streaming.Alphabet (Option Bool) 2 :=
  ⟨nativeGlyph, (fun v => if v 1 then some (v 0) else none), by intro x; cases x <;> rfl⟩

/-- Here tag scans the list discriminant, payload scans the frame tag,
and reject is reused for a frame data cell. Only list discriminants emit. -/
def rowDriver : Cursors.Driver Mode (Option Bool) (Option Bool) 2 1 2 :=
  { driver with letter := nativeGlyphs, output := nativeGlyph, transition := fun q x =>
      match q, x 0 with
      | .tag, some true => ⟨.payload, fun _ => 2, some (some true)⟩
      | .tag, some false => ⟨.done, fun _ => 2, none⟩
      | .payload, some true => ⟨.reject, fun _ => 2, none⟩
      | .payload, some false => ⟨.tag, fun _ => 2, none⟩
      | .reject, some _ => ⟨.payload, fun _ => 2, none⟩
      | _, _ => ⟨.done, fun _ => 1, none⟩ }

def rowStop (q : Mode) (_ : Fin 1 → Option Bool) := q == .done
def rowTM := Cursors.haltMachine rowDriver rowStop
def rowConfig (bits : Word) (pos : Nat) (q : Mode) (out : Word) :
    Config 2 2 2 :=
  Cursors.frame rowDriver (tape bits) ⟨q, fun _ => pos, out.map some⟩

def rowNext (q : Mode) (b : Bool) := (rowDriver.transition q fun _ => some b).mode
def rowEmit (q : Mode) (b : Bool) : Word :=
  if q = .tag ∧ b = true then [true] else []

theorem step_rows (pre tail out : Word) (b : Bool) (q : Mode) (hq : q ≠ .done) :
    Paper7.WordSimulation.MultiTape.step rowTM (rowConfig (pre ++ b::tail) pre.length q out) =
      rowConfig (pre ++ b::tail) (pre.length+1) (rowNext q b) (out ++ rowEmit q b) := by
  have seen : (fun i : Fin 1 => tape (pre ++ b::tail) i pre.length) = fun _ => some b := by
    funext i
    simp [tape]
  have live : rowStop q (fun i : Fin 1 => tape (pre ++ b::tail) i pre.length) = false := by
    cases q <;> simp_all [rowStop]
  unfold rowTM rowConfig
  rw [Cursors.active_one rowDriver rowStop _ _ live, seen]
  cases q <;> cases b
  all_goals try contradiction
  all_goals simp [rowDriver, Cursors.advance, rowNext, rowEmit, displacement]

private theorem run_one (c : Config 2 2 2) :
    Paper7.WordSimulation.MultiTape.run rowTM c 1 =
      Paper7.WordSimulation.MultiTape.step rowTM c := rfl

theorem skip_row_frame (pre w tail out : Word) :
    Paper7.WordSimulation.MultiTape.run rowTM
      (rowConfig (pre ++ (frame w ++ tail)) pre.length .payload out)
      (2*w.length+1) =
      rowConfig (pre ++ (frame w ++ tail)) (pre.length+(frame w).length) .tag out := by
  induction w generalizing pre with
  | nil => simpa [frame,rowNext,rowEmit,run_one] using step_rows pre tail out false .payload (by decide)
  | cons b w ih =>
    let suffix := frame w ++ tail
    let p1 := pre ++ [true]
    let p2 := p1 ++ [b]
    have first := step_rows pre (b::suffix) out true .payload (by decide)
    have second := step_rows p1 suffix out b .reject (by decide)
    have p1n : p1.length = pre.length+1 := by simp [p1]
    have p2n : p2.length = pre.length+2 := by simp [p2,p1]
    have bw : pre ++ (frame (b::w) ++ tail) = p2 ++ suffix := by
      simp [p2,p1,suffix,frame,List.append_assoc]
    have firstTwo :
        Paper7.WordSimulation.MultiTape.run rowTM
          (rowConfig (pre ++ (frame (b::w) ++ tail)) pre.length .payload out) 2 =
        rowConfig (p2 ++ suffix) p2.length .payload out := by
      rw [show Paper7.WordSimulation.MultiTape.run rowTM (rowConfig (pre ++ (frame (b::w) ++ tail)) pre.length .payload out) 2 = Paper7.WordSimulation.MultiTape.run rowTM (rowConfig (pre ++ (frame (b::w) ++ tail)) pre.length .payload out) (1+1) from rfl, Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,
        run_one]
      change Paper7.WordSimulation.MultiTape.step rowTM
        (Paper7.WordSimulation.MultiTape.step rowTM (rowConfig (pre ++ true::b::suffix) pre.length .payload out)) = _
      rw [first]
      have eqWord : pre ++ true::b::suffix = p1 ++ b::suffix := by simp [p1,List.append_assoc]
      rw [eqWord, ← p1n]
      rw [show rowNext .payload true = .reject from rfl, show rowEmit .payload true = [] from rfl, List.append_nil]
      rw [second]
      cases b <;> simp [rowNext,rowEmit,p2,List.append_assoc] <;> rfl
    rw [show 2*(b::w).length+1=2+(2*w.length+1) by simp; omega,
      Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,firstTwo]
    rw [show suffix = frame w ++ tail from rfl,ih p2,bw]
    congr 1
    simp [p2n,frame,frame_length]
    omega

theorem count_rows (enc : α → Word) (rows : List α) (pre tail out : Word) :
    Paper7.WordSimulation.MultiTape.run rowTM
      (rowConfig (pre ++ (encodeList enc rows ++ tail)) pre.length .tag out)
      (encodeList enc rows).length =
      rowConfig (pre ++ (encodeList enc rows ++ tail))
        (pre.length+(encodeList enc rows).length) .done (out ++ tally rows.length) := by
  induction rows generalizing pre out with
  | nil =>
    simpa [encodeList,rowNext,rowEmit,tally,run_one] using
      step_rows pre tail out false .tag (by decide)
  | cons a rows ih =>
    let mid := frame (enc a)
    let suffix := encodeList enc rows ++ tail
    let p1 := pre ++ [true]
    let p2 := p1 ++ mid
    have p1n : p1.length=pre.length+1 := by simp [p1]
    have p2n : p2.length=p1.length+mid.length := by simp [p2]
    have eBits : pre ++ (encodeList enc (a::rows) ++ tail) = p1 ++ (mid ++ suffix) := by
      simp [encodeList,p1,mid,suffix,List.append_assoc]
    have hLen : (encodeList enc (a::rows)).length =
        1+((2*(enc a).length+1)+(encodeList enc rows).length) := by
      rw [encoded_cons_length]; omega
    have hfirst := step_rows pre (mid++suffix) out true .tag (by decide)
    rw [hLen,Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,run_one]
    rw [show pre ++ (encodeList enc (a::rows) ++ tail) = pre ++ true::(mid++suffix) by
      simp [encodeList,mid,suffix,List.append_assoc],hfirst]
    simp only [rowNext,rowEmit,and_self,if_true]
    rw [show pre ++ true::(mid++suffix) = p1 ++ (mid++suffix) by simp [p1,List.append_assoc], ← p1n]
    rw [Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add]
    change Paper7.WordSimulation.MultiTape.run rowTM
      (Paper7.WordSimulation.MultiTape.run rowTM
        (rowConfig (p1 ++ (frame (enc a) ++ suffix)) p1.length .payload (out++[true]))
        (2*(enc a).length+1)) (encodeList enc rows).length = _
    rw [skip_row_frame]
    rw [show p1 ++ (frame (enc a) ++ suffix) = p2 ++ suffix by simp [p2,mid,List.append_assoc]]
    rw [← show p2.length=p1.length+(frame (enc a)).length from p2n]
    rw [show suffix = encodeList enc rows ++ tail from rfl, ih p2 (out++[true])]
    rw [show p2 ++ (encodeList enc rows ++ tail) = p1 ++ (mid ++ (encodeList enc rows ++ tail)) by
      simp [p2,List.append_assoc]]
    congr 1
    · rw [p2n,p1n]; simp only [mid,frame_length]; omega
    · simp [tally,List.replicate_succ,List.append_assoc]

#print axioms step_rows
#print axioms skip_row_frame
#print axioms count_rows
end SharpUpper.Canonical.Physical.CPCursor
