import Paper7.RawFamilyNativeMemory
import Paper7.AlgebraPermissionJetInverseMachine

/-! Unit inversion in the growing original ring from a single bare
finite source. No initial numerical heads or prepared structure table. -/
namespace Paper7.NativeRingBareInverse
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision MainReconstruction NativeFinite
  PermissionJetRingRegisters PermissionJetInverseCombined PermissionJetInverseRows PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem physical:∃C e:ℕ,
    ∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
      [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))],
      0<w → 0<ell → ∀x:AlgebraWord f w ell,IsUnit x →
      let F:=machineFamily
      let v:Fin 3→ℕ:=![w,ell,n]
      let xs:=PermissionJetInverseSource.file ell (array f hm degree x)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
      ∃t,t≤C*((RawFamily.file v xs).length+1)^e ∧
        let R:=run (RawFamily.machine F (by decide)) (RawFamily.boot F (by decide) (RawFamily.file v xs)) t
        let out:=fun z=>R.tape (RawFamily.memory F) z 0
        let inv:=PermissionCoordinateUnit.inverse x n w ell
        xs.length=w*(ell*(n+1)+(n+1)) ∧ x*inv=1 ∧
          (∀(q:Fin ell) (i:Fin (n+1)),view out (PermissionJetProductCell.slot w (result w ell n) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q inv) i)) ∧
          (RawFamily.machine F (by decide)).table[code (read R)]=none:=by
  let F:=machineFamily
  obtain ⟨C,e,exec_⟩:=RawFamily.physical F (by decide)
  refine ⟨C,e,?_⟩;intro w ell n f hm degree _ hw hl x unit
  let v:Fin 3→ℕ:=![w,ell,n]
  let xs:=PermissionJetInverseSource.file ell (array f hm degree x)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  obtain ⟨t,ht,mem,halt⟩:=exec_ v xs
  rw [RawFamily.native_memory,show F.rows v=code_ w ell n from actual v] at mem
  obtain ⟨correct,values⟩:=PermissionJetInverseRows.unit f hm degree hw hl x unit
  refine ⟨t,ht,(output f hm degree x).1,correct,?_,halt⟩;intro q i
  rw [funext mem]
  exact (values q i q.isLt i.isLt).trans (congrArg (encode w) (component f hm degree _ q i))

#print axioms physical
end Paper7.NativeRingBareInverse
