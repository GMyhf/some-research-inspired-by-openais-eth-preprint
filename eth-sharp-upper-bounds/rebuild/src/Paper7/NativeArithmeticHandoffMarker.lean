import Paper7.NativeArithmeticHandoffCapture
import Paper7.WordMultiTapePreset

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def matrixLane (F : Family 3):=(adapterLayout F).slot 4
def stamp (F : Family 3) (i : Fin (Layout.lanes sourceSize (targetSize F))) : Option Letter:=
  if i=matrixLane F then some (fun h=>decide (h=8)) else none
def original (F : Family 3) (D : Description) (xs : List Bool):=
  sourceState F xs false (Transpose.boot D.write)
def rawStart (F : Family 3) (D : Description) (xs : List Bool):=
  Sequential.transfer (fun _ : Fin 1=>false) (original F D xs)
def scannerEntry:=(Transpose.boot []).register
def tagged (F : Family 3) (D : Description) (xs : List Bool):=sourceState F xs true (Transpose.boot D.write)

theorem raw_zero (F : Family 3) (D : Description) (xs : List Bool) : (rawStart F D xs).head=fun _=>0:=by
  funext i
  change ((sourceLayout F).lookup i).elim 0 ((Transpose.boot D.write).head)=0
  rw [Transpose.initial_heads];cases (sourceLayout F).lookup i <;> rfl

theorem ground_same (F : Family 3) (xs : List Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9)
    (unchanged : ¬(i=matrixLane F ∧ z=0)) : ground F xs true i z h=ground F xs false i z h:=by
  cases e:(adapterLayout F).lookup i with
  | none=>simp [ground,e]
  | some j=>
    have same:=(adapterLayout F).slot_lookup i j e
    rw [←same] at unchanged ⊢
    rw [ground_top,ground_top]
    by_cases sameLane:j=4
    · subst j;have nz : z≠0:=by intro eq;exact unchanged ⟨rfl,eq⟩
      simp [nz]
    · have identical (a : Fin 5) (away : a≠4) :
          group (fun _ : Fin 3=>false) (bitTape xs z h) (true && decide (h=8 ∧ z=0)) a=
          group (fun _ : Fin 3=>false) (bitTape xs z h) (false && decide (h=8 ∧ z=0)) a:=by
        fin_cases a <;> first | rfl | exact (away rfl).elim
      exact identical j sameLane

theorem unchanged_cell (F : Family 3) (D : Description) (xs : List Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9)
    (off : ¬(i=matrixLane F ∧ z=0)) : (tagged F D xs).tape i z h=(original F D xs).tape i z h:=by
  change (sourceState F xs true (Transpose.boot D.write)).tape i z h=(sourceState F xs false (Transpose.boot D.write)).tape i z h
  simp only [sourceState,MultiTape.Placement.fill]
  cases a:(sourceLayout F).lookup i <;> cases b:low7.lookup h <;> first | rfl | exact ground_same F xs i z h off

theorem tagged_mark (F : Family 3) (D : Description) (xs : List Bool) (h : Fin 9) :
    (tagged F D xs).tape (matrixLane F) 0 h=decide (h=8):=by
  change (sourceState F xs true (Transpose.boot D.write)).tape ((adapterLayout F).slot 4) 0 h=_
  by_cases small:h.val<7
  · let a:Fin 7:=⟨h.val,small⟩
    have eq : low7.slot a=h:=rfl
    have ne:h≠8:=by intro x;have h8:=congrArg Fin.val x;change h.val=8 at h8;omega
    rw [←source_output,←eq,source_low,Transpose.blank_output,eq,decide_eq_false ne]
  · rw [source_high _ _ _ _ _ _ _ (by omega),ground_top,group_y];simp

theorem start_register (r u k : ℕ) (alpha : Streaming.Alphabet (Option X) B) (xs ys : List X) :
    (CounterCode.Fold.Replay.start r u k alpha xs).register=(CounterCode.Fold.Replay.start r u k alpha ys).register:=rfl

theorem mark_heads (F : Family 3) (xs : List Bool) (C : Config q sourceSize 7) :
    (sourceState F xs false C).head=(sourceState F xs true C).head:=rfl

set_option maxRecDepth 4096 in
theorem stamp_entry (F : Family 3) (D : Description) (xs : List Bool) :
    Sequential.transfer scannerEntry (Preset.paint (stamp F) (rawStart F D xs))=tagged F D xs:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨start_register _ _ _ _ [] D.write,mark_heads F xs (Transpose.boot D.write),?_⟩
  funext i z h
  change (if z=(rawStart F D xs).head i then (stamp F i).getD ((original F D xs).tape i z) h else (original F D xs).tape i z h)=(tagged F D xs).tape i z h
  rw [raw_zero]
  by_cases at_:z=0
  · subst z;rw [if_pos rfl]
    by_cases used:i=matrixLane F
    · subst i;simpa [stamp] using (tagged_mark F D xs h).symm
    · simpa [stamp,used] using (unchanged_cell F D xs i 0 h (by simp [used])).symm
  · rw [if_neg at_];exact (unchanged_cell F D xs i z h (by simp [at_])).symm

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.stamp_entry
