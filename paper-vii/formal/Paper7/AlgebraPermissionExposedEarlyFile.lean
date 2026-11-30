import Paper7.AlgebraPermissionExposedEarlyMachine

/-! The actual nonadaptive oracle protocol may return no words at all
on early exits. The same ordinary machine then returns the full
original answer using only the source bytes. -/
namespace Paper7.PermissionExposedEarlyFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionTransferRank NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀a,Fintype.card (Fiber F a)≤3)→(∀c∈F,c.length≤3) →
      ∀(geo:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ),
        Fields.bits (f (PermissionExposedEarlySource.source F geo full j p H dt))=
          BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,o,f,C,e,printer,value⟩:=PermissionExposedSliceFile.ordinary PermissionExposedEarlyMachine.program (by decide)
    PermissionExposedEarlyMachine.dest PermissionExposedNamedCount.width_
  refine ⟨D,o,f,C,e,printer,?_⟩
  intro n F small three geo full j p H dt
  exact (value (PermissionExposedRawPostFile.dim F p H dt) (PermissionExposedEarlySource.data F geo full j p H dt)).trans
    (PermissionExposedEarlyMachine.reached F small three geo full j p H dt)

theorem empty_data {n:ℕ} (F:CNF (Fin n)) (early:Fintype.card (Position F)=0 ∨ []∈F)
    (geo:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ):
    PermissionExposedEarlySource.data F geo full j p H dt=List.replicate (n+1) false++write F:=by
  rw [PermissionExposedEarlySource.data,if_pos early];rfl

#print axioms ordinary
end Paper7.PermissionExposedEarlyFile
