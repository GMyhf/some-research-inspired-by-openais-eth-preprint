import Paper7.RawFamilyNativeMemory
import Paper7.AlgebraPermissionModulusWordOutput

/-! The actual original edge count and working precision determine the
public irreducible modulus by one ordinary source-file computation. -/
namespace Paper7.NativeRingBareModulus
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
  PermissionModulusWordOutput PermissionModulusSchedule

theorem physical:∃C e:ℕ,∀s w:ℕ,
    let F:=machineFamily
    let v:Fin 2→ℕ:=![s,w]
    ∃t,t≤C*((RawFamily.file v []).length+1)^e ∧
      let R:=run (RawFamily.machine F (by decide)) (RawFamily.boot F (by decide) (RawFamily.file v [])) t
      let out:=fun z=>R.tape (RawFamily.memory F) z 0
      let f:=PermissionModulusLift.lifted s
      f.Monic ∧ f.natDegree=4*Nat.clog 2 (max 2 s) ∧
      Irreducible (f.map PermissionCoordinateUnramified.red) ∧
      (∀j,j<width s+1 → view out (wordBase s+w*j) w=
        encode w (TruncatedProbeMenu.reduce w (f.coeff j))) ∧
      (RawFamily.machine F (by decide)).table[code (read R)]=none:=by
  let F:=machineFamily
  obtain ⟨C,e,exec_⟩:=RawFamily.physical F (by decide)
  refine ⟨C,e,?_⟩;intro s w
  let v:Fin 2→ℕ:=![s,w]
  obtain ⟨t,ht,mem,halt⟩:=exec_ v []
  refine ⟨t,ht,PermissionModulusLift.monic s,PermissionModulusLift.natDegree s,
    PermissionModulusLift.irreducible s,?_,halt⟩
  rw [funext mem,show F=allT (.var 0) (.var 1) from by unfold F machineFamily;rfl]
  exact values (.var 0) (.var 1) v _

#print axioms physical
end Paper7.NativeRingBareModulus
