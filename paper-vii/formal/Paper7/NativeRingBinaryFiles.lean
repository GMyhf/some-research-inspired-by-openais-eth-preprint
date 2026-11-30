import Paper7.RawFamilyRAMViews
import Paper7.NativeRingBareProduct
import Paper7.NativeRingBareInverse
import Paper7.NativeRingBareModulus

/-! All growing finite-ring coordinates are actual slices of a standard
binary output file returned by one fixed ordinary transducer. The file
and original input lengths, delimiter cells, zeroes and port resets
are covered by the same polynomial execution contract. -/
namespace Paper7.NativeRingBinaryFiles
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision NativeFinite
  PermissionCompanionSource PermissionCompanionCombined PermissionCompanionPolynomial PermissionJetRingRegisters
  PermissionJetProductCell PermissionCoordinateGrid PermissionCoordinateJet MainReconstruction Polynomial
  CircuitLanguages ReductionLanguages
open scoped Polynomial

theorem product:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A h : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^h) ∧
      ∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (x y:AlgebraWord f w ell),
        let xs:=PermissionCompanionSource.file ell (array f hm degree x) (array f hm degree y)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let source:=RawFamily.binarySource (by decide : 3≤252) ![w,ell,n] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (bank w ell (n+1)) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q (x*y)) i):=by
  let F:=PermissionJetProductOriginal.machineFamily
  obtain ⟨D,out,compute,A,h,printer,values⟩:=RawFamily.array_files F (by decide)
  refine ⟨D,out,compute,A,h,printer,?_⟩
  intro w ell n f hm degree x y
  dsimp only
  intro q i
  let v:Fin 3→ℕ:=![w,ell,n]
  let xs:=PermissionCompanionSource.file ell (array f hm degree x) (array f hm degree y)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have printed:F.rows v=PermissionJetProductOriginal.code_ w ell n:=by
    unfold F PermissionJetProductOriginal.machineFamily
    exact PermissionJetProductOriginal.emitted _ _ _ v
  have result_:=values v xs (slot w (bank w ell (n+1)) (n+1) q i) w
  rw [printed] at result_
  apply result_.trans
  exact ((PermissionJetProductOriginal.output f hm degree x y).2 q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i))

theorem inverse:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A h : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^h) ∧
      ∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))],
        0<w → 0<ell → ∀x:AlgebraWord f w ell,IsUnit x →
        let xs:=PermissionJetInverseSource.file ell (array f hm degree x)
          (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let source:=RawFamily.binarySource (by decide : 3≤252) ![w,ell,n] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        let inv:=PermissionCoordinateUnit.inverse x n w ell
        x*inv=1 ∧ ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (PermissionJetInverseRows.result w ell n) (n+1) q i) w=
            encode w (coord (basis f hm degree) w (readJet ell q inv) i):=by
  let F:=PermissionJetInverseCombined.machineFamily
  obtain ⟨D,out,compute,A,h,printer,values⟩:=RawFamily.array_files F (by decide)
  refine ⟨D,out,compute,A,h,printer,?_⟩
  intro w ell n f hm degree _ hw hl x unit
  obtain ⟨unit_,val⟩:=PermissionJetInverseRows.unit f hm degree hw hl x unit
  refine ⟨unit_,?_⟩;intro q i
  let v:Fin 3→ℕ:=![w,ell,n]
  let xs:=PermissionJetInverseSource.file ell (array f hm degree x)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have result_:=values v xs (slot w (PermissionJetInverseRows.result w ell n) (n+1) q i) w
  rw [show F.rows v=PermissionJetInverseRows.code_ w ell n from PermissionJetInverseCombined.actual v] at result_
  exact result_.trans ((val q i q.isLt i.isLt).trans (congrArg (encode w) (component f hm degree _ q i)))

theorem modulus:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A h : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^h) ∧
      ∀s w:ℕ,
        let source:=RawFamily.binarySource (by decide : 2≤252) ![s,w] []
        let data:=NativeBinary.memory (Fields.bits (compute source))
        let f:=PermissionModulusLift.lifted s
        f.Monic ∧ f.natDegree=4*Nat.clog 2 (max 2 s) ∧
        Irreducible (f.map PermissionCoordinateUnramified.red) ∧
        ∀j,j<PermissionModulusSchedule.width s+1 →
          view data (RawFamily.outputBase source+PermissionModulusWordOutput.wordBase s+w*j) w=
            encode w (TruncatedProbeMenu.reduce w (f.coeff j)):=by
  let F:=PermissionModulusWordOutput.machineFamily
  obtain ⟨D,out,compute,A,h,printer,values⟩:=RawFamily.array_files F (by decide)
  refine ⟨D,out,compute,A,h,printer,?_⟩
  intro s w
  refine ⟨PermissionModulusLift.monic s,PermissionModulusLift.natDegree s,PermissionModulusLift.irreducible s,?_⟩
  intro j hj
  let v:Fin 2→ℕ:=![s,w]
  have result_:=values v [] (PermissionModulusWordOutput.wordBase s+w*j) w
  have value:=PermissionModulusWordOutput.values (.var 0) (.var 1) v (NativeBinary.memory []) j hj
  rw [show F=PermissionModulusWordOutput.allT (.var 0) (.var 1) from by unfold F PermissionModulusWordOutput.machineFamily;rfl] at result_
  simpa only [Nat.add_assoc] using result_.trans value

#print axioms product
#print axioms inverse
#print axioms modulus
end Paper7.NativeRingBinaryFiles
