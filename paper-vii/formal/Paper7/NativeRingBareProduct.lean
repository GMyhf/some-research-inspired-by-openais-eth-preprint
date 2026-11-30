import Paper7.RawFamilyNativeMemory
import Paper7.AlgebraPermissionJetProductOriginal

/-! The growing extension/jet product starts from its one original
finite source file. All dimensions and both input arrays are read by
the real machine; the multiplication structure is generated internally. -/
namespace Paper7.NativeRingBareProduct
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision NativeFinite
  PermissionCompanionSource PermissionCompanionCombined PermissionCompanionPolynomial PermissionJetRingRegisters
  PermissionJetProductCell PermissionCoordinateGrid PermissionCoordinateJet MainReconstruction Polynomial
open scoped Polynomial

theorem physical:∃C e:ℕ,
    ∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
      (x y:AlgebraWord f w ell),
      let F:=PermissionJetProductOriginal.machineFamily
      let v:Fin 3→ℕ:=![w,ell,n]
      let xs:=file ell (array f hm degree x) (array f hm degree y)
        (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
      ∃t,t≤C*((RawFamily.file v xs).length+1)^e ∧
        let R:=run (RawFamily.machine F (by decide)) (RawFamily.boot F (by decide) (RawFamily.file v xs)) t
        let out:=fun z=>R.tape (RawFamily.memory F) z 0
        xs.length=w*(2*(ell*(n+1))+(n+1)) ∧
          (∀(q:Fin ell) (i:Fin (n+1)),view out (slot w (bank w ell (n+1)) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (x*y)) i)) ∧
          (RawFamily.machine F (by decide)).table[code (read R)]=none:=by
  let F:=PermissionJetProductOriginal.machineFamily
  obtain ⟨C,e,exec_⟩:=RawFamily.physical F (by decide)
  refine ⟨C,e,?_⟩;intro w ell n f hm degree x y
  let v:Fin 3→ℕ:=![w,ell,n]
  let xs:=file ell (array f hm degree x) (array f hm degree y)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  obtain ⟨t,ht,mem,halt⟩:=exec_ v xs
  have printed:F.rows v=PermissionJetProductOriginal.code_ w ell n:=by
    unfold F PermissionJetProductOriginal.machineFamily
    exact PermissionJetProductOriginal.emitted _ _ _ v
  rw [RawFamily.native_memory,printed] at mem
  obtain ⟨len,values⟩:=PermissionJetProductOriginal.output f hm degree x y
  refine ⟨t,ht,len,?_,halt⟩;intro q i
  rw [funext mem]
  exact (values q i q.isLt i.isLt).trans (congrArg (encode w) (component f hm degree _ q i))

#print axioms physical
end Paper7.NativeRingBareProduct
