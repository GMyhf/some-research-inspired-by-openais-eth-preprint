import Paper7.NativeValueSpaceTransition

/-! The finite-window transition is exactly one actual oracle-machine
transition at every bounded time, with the old tape preserved off the
selected cell. -/
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Relativized ReductionLanguages
set_option maxHeartbeats 800000

def pack (R:ℕ) (C:Config q k 2):Window q k:=⟨R,C.register,fun i=>BoundedSpace.index_ R (C.head i),
  fun i b j=>C.tape i (BoundedSpace.place R j) b⟩
def Inside (C:Config q k 2) (R:ℕ):Prop:=∀i,-(R:ℤ)≤C.head i ∧ C.head i≤(R:ℤ)

theorem key_pack (C:Config q k 2) (g:Inside C R):(pack R C).key=read C:=by
  funext i;rcases i with i|⟨i,b⟩
  · rfl
  · change C.tape i (BoundedSpace.place R (BoundedSpace.index_ R _)) b=_
    rw [BoundedSpace.position (g i).1 (g i).2];rfl

theorem stationary_id (C:Config q k 2):applyAction (stationary (read C)) C=C:=by
  let device:WordSimulation.MultiTape.Machine q k 2:=⟨Vector.replicate _ none⟩
  have stop:device.table[code (WordSimulation.MultiTape.read C)]=none:=by simp [device]
  have result_:=halted device C stop
  simpa only [step,result,stop,Option.getD_none,decode_code] using result_

theorem physical (M:Relativized.Machine q k) (A:Files.Word→Bool) (C:Config q k 2) (t:ℕ):
    M.tick A t C=applyAction (chosen M (A (M.scan C 0 t)) (read C)) C:=by
  unfold Relativized.Machine.tick chosen Relativized.Machine.command
  cases M.table[code (read C)] <;>simp only [stationary_id]

theorem place_injective (R:ℕ):Function.Injective (BoundedSpace.place R):=by
  intro i j equal;apply Fin.ext;unfold BoundedSpace.place at equal;omega
theorem location {R:ℕ} {z:ℤ} (g:-(R:ℤ)≤z ∧ z≤(R:ℤ)):
    ((BoundedSpace.index_ R z).val:ℤ)=z+(R:ℤ):=by
  have h:=BoundedSpace.position g.1 g.2
  change ((BoundedSpace.index_ R z).val:ℤ)-(R:ℤ)=z at h;omega

theorem move_index {R:ℕ} (d:Fin 3) (z:ℤ) (g:-(R:ℤ)≤z ∧ z≤(R:ℤ))
    (h:-(R:ℤ)≤z+displacement d ∧ z+displacement d≤(R:ℤ)):
    movePos d (BoundedSpace.index_ R z)=BoundedSpace.index_ R (z+displacement d):=by
  apply Fin.ext
  have src:=location g;have dst:=location h
  fin_cases d
  · simp only [movePos];change ((BoundedSpace.index_ R z).val-1)=_
    change (((BoundedSpace.index_ R (z+-1)).val:ℕ):ℤ)=z+-1+R at dst
    change -(R:ℤ)≤z+-1 ∧ z+-1≤(R:ℤ) at h
    change (BoundedSpace.index_ R z).val-1=(BoundedSpace.index_ R (z+-1)).val;omega
  · change (movePos 1 (BoundedSpace.index_ R z)).val=(BoundedSpace.index_ R (z+0)).val;simp [movePos]
  · change ((BoundedSpace.index_ R (z+1)).val:ℤ)=z+1+R at dst
    change -(R:ℤ)≤z+1 ∧ z+1≤(R:ℤ) at h
    have room:(BoundedSpace.index_ R z).val+1<2*R+1:=by omega
    change (movePos 2 (BoundedSpace.index_ R z)).val=(BoundedSpace.index_ R (z+1)).val
    simp [movePos,room];omega

theorem perform (M:Relativized.Machine q k) (b:Bool) (C:Config q k 2) (R:ℕ) (g:Inside C R)
    (h:Inside (applyAction (chosen M b (read C)) C) R):
    advance M (b,pack R C)=pack R (applyAction (chosen M b (read C)) C):=by
  let a:=chosen M b (read C)
  have use_:action M (b,pack R C)=a:=congrArg (chosen M b) (key_pack C g)
  unfold advance;rw [use_];unfold pack
  congr 1
  · funext t;exact move_index (a.move t) (C.head t) (g t) (h t)
  · funext t bit j
    change (if j=BoundedSpace.index_ R (C.head t) then a.write t bit else C.tape t (BoundedSpace.place R j) bit)=
      (if BoundedSpace.place R j=C.head t then a.write t bit else C.tape t (BoundedSpace.place R j) bit)
    have law:j=BoundedSpace.index_ R (C.head t) ↔BoundedSpace.place R j=C.head t:=by
      constructor
      · rintro rfl;exact BoundedSpace.position (g t).1 (g t).2
      · intro eq;exact place_injective R (eq.trans (BoundedSpace.position (g t).1 (g t).2).symm)
    simp only [law]
end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.physical
#print axioms Paper7.NativeValueOracle.SpaceWindow.perform
