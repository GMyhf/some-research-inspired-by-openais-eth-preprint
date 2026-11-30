import Paper7.NativeBooleanBinaryMedia
import Paper7.NativeBooleanZeroPadding

/-! A zero extension changes no physical input cell. The original
finite-file machine therefore starts in exactly the same configuration. -/
namespace Paper7.NativeBoolean.BinaryQuery
open NativeBinary WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeArithmeticFile BinaryCode

theorem same_media (F : Family 3) (D : Description) (xs ys : List Bool)
    (same : memory xs=memory ys) : Handoff.start F D xs=Handoff.start F D ys:=by
  obtain ⟨hx,mx⟩:=Handoff.initial_media F D xs
  obtain ⟨hy,my⟩:=Handoff.initial_media F D ys
  apply Config.mk.injEq .. |>.mpr
  refine ⟨(control_independent F D xs).trans (control_independent F D ys).symm,hx.trans hy.symm,?_⟩
  funext i z h
  change (Handoff.start F D xs).tape i z h=(Handoff.start F D ys).tape i z h
  rw [mx,my]
  have bits : Handoff.bitTape xs z h=Handoff.bitTape ys z h:=by
    unfold Handoff.bitTape
    change (if h=0 then memory xs z else false)=(if h=0 then memory ys z else false)
    rw [same]
  rw [bits]

theorem padded_start (F : Family 3) (D : Description) (W : ℕ) (fit : D.inputs≤W)
    (x : Fin D.inputs→Bool) :
    Handoff.start F D (List.ofFn (padded D.inputs W x))=Handoff.start F D (List.ofFn x):=
  same_media F D _ _ (padded_memory fit x)

theorem restricted_start (F : Family 3) (D : Description) (W : ℕ) (fit : D.inputs≤W)
    (y : Fin W→Bool) (zeros : tailZero D.inputs y) :
    Handoff.start F D (List.ofFn y)=Handoff.start F D (List.ofFn (restricted fit y)):=
  same_media F D _ _ (restricted_memory fit y zeros)

#print axioms padded_start
#print axioms restricted_start
end Paper7.NativeBoolean.BinaryQuery
