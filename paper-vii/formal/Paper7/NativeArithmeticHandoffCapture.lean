import Paper7.NativeArithmeticHandoffPorts
import Paper7.NativeArithmeticHandoffFinish

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def ground (F : Family 3) (xs : List Bool) (marked : Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9) : Bool:=
  match (adapterLayout F).lookup i with
  | some j=>group (fun _=>false) (bitTape xs z h) (marked && decide (h=8 ∧ z=0)) j
  | none=>false
def backdrop (q : ℕ) (F : Family 3) (xs : List Bool) (marked : Bool) : Config q (Layout.lanes sourceSize (targetSize F)) 9:=
  ⟨fun _=>false,fun _=>0,ground F xs marked⟩
def sourceState (F : Family 3) (xs : List Bool) (marked : Bool) (C : Config q sourceSize 7):=
  MultiTape.Placement.fill (sourceLayout F) low7 (backdrop q F xs marked) C
def captured (F : Family 3) (D : Description) (xs : List Bool):=
  Sequential.transfer (glyph .walk) (sourceState F xs true (Transpose.media D))

theorem ground_top (F : Family 3) (xs : List Bool) (mark : Bool) (i : Fin 5) (z : ℤ) (h : Fin 9) :
    ground F xs mark ((adapterLayout F).slot i) z h=
      group (fun _=>false) (bitTape xs z h) (mark && decide (h=8 ∧ z=0)) i:=by rw [ground,(adapterLayout F).lookup_slot]
theorem source_head (F : Family 3) (i : Fin sourceSize) (C : Config q sourceSize 7) (xs : List Bool) (mark : Bool) :
    (sourceState F xs mark C).head ((sourceLayout F).slot i)=C.head i:=by simp [sourceState,MultiTape.Placement.fill,(sourceLayout F).lookup_slot]
theorem source_low (F : Family 3) (i : Fin sourceSize) (C : Config q sourceSize 7) (xs : List Bool) (mark : Bool) (z : ℤ) (h : Fin 7) :
    (sourceState F xs mark C).tape ((sourceLayout F).slot i) z (low7.slot h)=C.tape i z h:=by simp [sourceState,MultiTape.Placement.fill,(sourceLayout F).lookup_slot,low7.lookup_slot]
theorem source_high (F : Family 3) (C : Config q sourceSize 7) (xs : List Bool) (mark : Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (z : ℤ) (h : Fin 9) (hi : 7≤h.val) :
    (sourceState F xs mark C).tape i z h=ground F xs mark i z h:=by
  have none_ : low7.lookup h=none:=by simp [low7,MultiTape.Placement.Layout.prefix,Nat.not_lt_of_le hi]
  simp only [sourceState,MultiTape.Placement.fill,none_];cases (sourceLayout F).lookup i <;> rfl
theorem source_unused (F : Family 3) (C : Config q sourceSize 7) (xs : List Bool) (mark : Bool) (i : Fin (Layout.lanes sourceSize (targetSize F))) (off : (sourceLayout F).lookup i=none) :
    (sourceState F xs mark C).head i=0 ∧ (sourceState F xs mark C).tape i=ground F xs mark i:=by
  constructor
  · simp [sourceState,MultiTape.Placement.fill,off,backdrop]
  · funext z h;simp [sourceState,MultiTape.Placement.fill,off,backdrop]

theorem captured_parameters (F : Family 3) (D : Description) (xs : List Bool) (i : Fin 3) (z : ℤ) (h : Fin 9) :
    (captured F D xs).tape ((adapterLayout F).slot (slot i)) z h=parameter true (values D i) (values D i) z h:=by
  change (sourceState F xs true (Transpose.media D)).tape _ _ _=_
  rw [param_initial]
  by_cases low:h.val<7
  · let a:Fin 7:=⟨h.val,low⟩
    have eq : low7.slot a=h:=rfl
    rw [←source_parameter,←eq,source_low,roots]
    simp [eq,low]
  · rw [source_high _ _ _ _ _ _ _ (by omega),ground_top,group_param];simp [low]

theorem low_matrix (fs : List Bool) (z : ℤ) (a : Fin 7) :
    Transpose.physicalBit (Streaming.sym false fs z) a=matrixTape fs z (low7.slot a):=by
  fin_cases a <;> rfl

theorem captured_output (F : Family 3) (D : Description) (xs : List Bool) (z : ℤ) (h : Fin 9) :
    (captured F D xs).tape ((adapterLayout F).slot 4) z h=matrixTape (Transpose.served D) z h:=by
  change (sourceState F xs true (Transpose.media D)).tape _ _ _=_
  by_cases low:h.val<7
  · let a:Fin 7:=⟨h.val,low⟩
    have eq : low7.slot a=h:=rfl
    rw [←source_output,←eq,source_low,Transpose.output_data]
    exact low_matrix ..
  · rw [source_high _ _ _ _ _ _ _ (by omega),ground_top,group_y]
    have ne:h≠0:=by intro e;subst h;contradiction
    by_cases eight:h=8 <;> simp [matrixTape,ne,eight]

theorem captured_ready (F : Family 3) (D : Description) (xs : List Bool) :
    MultiTape.Placement.restrict (adapterLayout F) all9 (captured F D xs)=ready (values D) (Transpose.served D) xs 0:=by
  let S:=sourceState F xs true (Transpose.media D)
  have unused:=source_unused F (Transpose.media D) xs true ((adapterLayout F).slot 3) (Layout.raw_empty sourcePorts _)
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · apply group_ext
    · intro i;rw [group_param];change S.head ((adapterLayout F).slot (slot i))=((remain (values D) 0 i):ℤ)
      rw [←source_parameter,source_head,numeric];rfl
    · rw [group_x];simpa using unused.1
    · rw [group_y];change S.head ((adapterLayout F).slot 4)=((payload (Transpose.served D) xs 0).length:ℤ)
      rw [←source_output,source_head,Transpose.output_head];simp [payload]
  · apply group_ext
    · intro i;funext z h;rw [group_param];exact captured_parameters F D xs i z h
    · funext z h;rw [group_x];change S.tape ((adapterLayout F).slot 3) z h=bitTape xs z h
      rw [unused.2,ground_top,group_x]
    · funext z h;rw [group_y]
      simp only [payload,List.take_zero,List.append_nil];exact captured_output F D xs z h

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.captured_ready
