import Paper7.NativeMomentMachine
import Paper7.RawFamilyRAMViews

/-! One fixed ordinary binary transducer returns every coordinate of
the moment computed from the actual binary index and assignment files. -/
namespace Paper7.NativeMoment
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  PermissionCompanionPolynomial PermissionJetProductCell PermissionJetRingRegisters
  CircuitLanguages NativeFinite MainReconstruction Polynomial
open scoped Polynomial

theorem binary_file:
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(w ell n h N count:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (index:ℕ→ℕ) (bits:ℕ→Bool) (_bounded:∀j,j<N → index j<2^h),
        let xs:=sourceFile h N index bits (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let source:=RawFamily.binarySource (by decide : 6≤252) ![w,ell,n,h,N,count] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q:Fin ell) (i:Fin (n+1)),
          view data (RawFamily.outputBase source+slot w (accumulator w n h N) (n+1) q i) w=
            encode w (coord (basis f hm degree) w
              (readJet ell q (moment (AlgebraWord f w ell) N count index bits)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n h N count f hm degree index bits bounded
  dsimp only
  intro q i
  let xs:=sourceFile h N index bits (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have file_:=values ![w,ell,n,h,N,count] xs (slot w (accumulator w n h N) (n+1) q i) w
  have result_:=source_output f hm degree w ell h N count index bits bounded
  dsimp only at result_
  have rendered:machineFamily.rows ![w,ell,n,h,N,count]=allRows w ell n h N count:=by
    rw [machineFamily,all_printed]
    rfl
  rw [rendered] at file_
  exact file_.trans ((result_ q i q.isLt i.isLt).trans (congrArg (encode w) (component f hm degree _ q i)))

#print axioms binary_file
end Paper7.NativeMoment
