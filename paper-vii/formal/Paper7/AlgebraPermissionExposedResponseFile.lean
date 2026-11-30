import Paper7.AlgebraPermissionExposedResponseRun
import Paper7.AlgebraPermissionExposedSliceFile

/-! The ordinary postprocessor accepts the original CNF and the native
word stream with one end token per actual answer. It returns exactly
all the model-count bits, including zero high bits. -/
namespace Paper7.PermissionExposedResponseFile
open DefinitionalCNF CNFCloning PermissionExposedNamedIncidence PermissionExposedGeometry PermissionTransferRank
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀a,Fintype.card (Fiber F a)≤3)→(∀c∈F,c.length≤3) →
      ∀(geo:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p P dt:ℕ),
        Fields.bits (f (PermissionExposedResponseSource.source F geo full j p P dt))=
          BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,o,f,C,e,printer,value⟩:=PermissionExposedSliceFile.ordinary PermissionExposedResponseRun.program (by decide) (.constant 0) PermissionExposedNamedCount.width_
  refine ⟨D,o,f,C,e,printer,?_⟩
  intro n F small three geo full j p P dt
  exact (value (PermissionExposedRawPostFile.dim F p P dt) (PermissionExposedResponseSource.data F geo full j p P dt)).trans
    (PermissionExposedResponseRun.computed F small three geo full j p P dt)

#print axioms ordinary
end Paper7.PermissionExposedResponseFile
