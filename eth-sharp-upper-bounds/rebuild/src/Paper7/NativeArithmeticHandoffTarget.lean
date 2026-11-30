import Paper7.NativeArithmeticHandoffCapture
import Paper7.WordMultiTapeResumePlaced

/-! The four shared physical tapes and the untouched fresh tapes are
exactly the standard boot configuration of every three-parameter
row family. The data track contains the full appended finite file. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def adapted (F : Family 3) (D : Description) (xs : List Bool):=
  MultiTape.Placement.fill (adapterLayout F) all9 (captured F D xs)
    (rewinding (values D) (Transpose.served D) xs 0)
def entry (F : Family 3):=(F.boot (fun _=>0) (fun _=>false)).register
def solverEntry (F : Family 3) (D : Description) (xs : List Bool):=Sequential.transfer (entry F) (adapted F D xs)

theorem adapted_head (F : Family 3) (D : Description) (xs : List Bool) (i : Fin 5) :
    (adapted F D xs).head ((adapterLayout F).slot i)=group (fun _=>0) (xs.length:ℤ) 0 i:=by
  simp [adapted,MultiTape.Placement.fill,(adapterLayout F).lookup_slot,rewinding,cfg]
theorem adapted_tape (F : Family 3) (D : Description) (xs : List Bool) (i : Fin 5) (z : ℤ) (h : Fin 9) :
    (adapted F D xs).tape ((adapterLayout F).slot i) z h=
      group (fun t=>parameter false 0 (values D t)) (bitTape xs) (matrixTape (Transpose.served D++xs)) i z h:=by
  simp [adapted,MultiTape.Placement.fill,(adapterLayout F).lookup_slot,all9,MultiTape.Placement.Layout.refl,rewinding,cfg]

theorem fresh (F : Family 3) (D : Description) (xs : List Bool) (i : Fin (targetSize F)) :
    let k:=Layout.solverFresh sourceSize i
    (adapted F D xs).head k=0 ∧ ∀z h,(adapted F D xs).tape k z h=false:=by
  let k:=Layout.solverFresh sourceSize i
  have free : (sourceLayout F).lookup k=none:=Layout.unused_target sourcePorts i
  have other : (adapterLayout F).lookup k=none:=Layout.fresh_off sourceSize i
  have base:=source_unused F (Transpose.media D) xs true k free
  constructor
  · change ((adapterLayout F).lookup k).elim ((captured F D xs).head k) _=_
    rw [other];exact base.1
  · intro z h
    change (adapted F D xs).tape k z h=false
    simp only [adapted,MultiTape.Placement.fill,other]
    change (sourceState F xs true (Transpose.media D)).tape k z h=false
    rw [base.2,ground,other]

theorem target_unwired (F : Family 3) (i : Fin (targetSize F)) (off : (targetPorts F).lookup i=none) :
    (3 ≤ i.val) ∧ i.val≠3+F.recordPrinter.scratch+3:=by
  have no (p : Fin 4) : (targetPorts F).slot p≠i:=by
    intro eq;rw [←eq,(targetPorts F).lookup_slot] at off;contradiction
  constructor
  · by_contra! h
    let a:Fin 3:=⟨i.val,h⟩
    have same : (targetPorts F).slot a.castSucc=i:=by apply Fin.ext;change (targetPort F a.castSucc).val=i.val;rw [targetPort,Fin.lastCases_castSucc];rfl
    exact no _ same
  · intro eq;exact no (Fin.last 3) (Fin.ext eq.symm)

theorem flag_track (j : Fin 8) : low8.slot j=7 ↔ j=Fin.last 7:=by
  constructor
  · intro eq;apply Fin.ext;exact congrArg (fun k : Fin 9=>k.val) eq
  · intro eq;subst j;rfl
theorem bit_track (j : Fin 8) : low8.slot j=0 ↔ j=0:=by
  constructor
  · intro eq;apply Fin.ext;exact congrArg (fun k : Fin 9=>k.val) eq
  · intro eq;subst j;rfl
theorem no_marker (j : Fin 8) : low8.slot j≠8:=by
  intro eq;have h:=congrArg (fun k : Fin 9=>k.val) eq;change j.val=8 at h;have:=j.isLt;omega

theorem project_family (F : Family 3) (v : Fin 3→ℕ) (fs xs : List Bool)
    (C : Config q (Layout.lanes sourceSize (targetSize F)) 9)
    (heads : ∀i,C.head ((adapterLayout F).slot i)=group (fun _=>0) (xs.length:ℤ) 0 i)
    (cells : ∀i z h,C.tape ((adapterLayout F).slot i) z h=
      group (fun t=>parameter false 0 (v t)) (bitTape xs) (matrixTape (fs++xs)) i z h)
    (blank : ∀i,let k:=Layout.solverFresh sourceSize i
      C.head k=0 ∧ ∀z h,C.tape k z h=false) :
    MultiTape.Placement.restrict (targetLayout F) low8 (Sequential.transfer (entry F) C)=
      F.boot v (Streaming.sym false (fs++xs)):=by
  let M:=Streaming.sym false (fs++xs)
  have mapped (p : Fin 4) : (targetLayout F).slot ((targetPorts F).slot p)=(adapterLayout F).slot (Layout.common p):=Layout.target_at (targetPorts F) _ p
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · change _=(F.boot v M).head
    rw [F.boot_heads];funext i
    change C.head ((targetLayout F).slot i)=0
    cases h:(targetPorts F).lookup i with
    | none=>change C.head (Layout.targetSlot (targetPorts F) sourceSize i)=0
            rw [Layout.targetSlot,h];exact (blank i).1
    | some p=>
      rw [←(targetPorts F).slot_lookup i p h,mapped]
      rw [heads]
      refine Fin.lastCases rfl (fun a=>?_) p
      simp [Layout.common]
  · funext i z j
    change C.tape ((targetLayout F).slot i) z (low8.slot j)=(F.boot v M).tape i z j
    rw [F.boot_tape]
    cases h:(targetPorts F).lookup i with
    | none=>
      obtain ⟨ge,ne⟩:=target_unwired F i h
      rw [dif_neg (Nat.not_lt_of_le ge),if_neg (by simp [ne])]
      change C.tape (Layout.targetSlot (targetPorts F) sourceSize i) z (low8.slot j)=false
      rw [Layout.targetSlot,h];exact (blank i).2 z _
    | some p=>
      rw [←(targetPorts F).slot_lookup i p h,mapped]
      refine Fin.lastCases ?_ (fun a=>?_) p
      · rw [show (targetPorts F).slot (Fin.last 3)=dataSlot F from rfl]
        change C.tape ((adapterLayout F).slot 4) z (low8.slot j)=
          (if h:(dataSlot F).val<3 then _ else _)
        rw [cells,group_y,dif_neg (by rw [data_val];omega),data_val]
        simp [matrixTape,bit_track,no_marker,M]
      · have sel : (targetPorts F).slot a.castSucc=parameterSlot F a:=by change targetPort F a.castSucc=parameterSlot F a;rw [targetPort,Fin.lastCases_castSucc]
        rw [sel]
        change C.tape ((adapterLayout F).slot (Layout.common a.castSucc)) z (low8.slot j)=
          (if h:(parameterSlot F a).val<3 then _ else _)
        simp only [Layout.common,Fin.lastCases_castSucc,cells,group_param,param_final,parameterSlot,flag_track,dif_pos a.isLt]

theorem target_boot (F : Family 3) (D : Description) (xs : List Bool) :
    MultiTape.Placement.restrict (targetLayout F) low8 (solverEntry F D xs)=
      F.boot (values D) (Streaming.sym false (Transpose.served D++xs)):=by
  exact project_family F (values D) (Transpose.served D) xs (adapted F D xs) (adapted_head F D xs)
    (adapted_tape F D xs) (fresh F D xs)

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.target_boot
