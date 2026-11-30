import Paper7.AlgebraPermissionExposedNamedReply
import Paper7.AlgebraPermissionExposedRawPostFile

/-! The actual raw observations on the very compact queries that were
printed feed the same ordinary exact solver. Both native observations
are allowed separately at each point, and every original declared
coordinate contributes to the restored answer. -/
namespace Paper7.PermissionExposedNamedPost
open DefinitionalCNF CNFCloning PermissionTransferRank PermissionTransferTables PermissionTransferPublicSchedule
  PermissionExposedRun PermissionExposedGeometry PermissionExposedNamedIncidence PermissionExposedNamedReply
  PermissionExposedRawPostCore PermissionExposedOriginalCount PermissionExposedOrderedReplies
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)

noncomputable def input (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):List Bool:=
  preBytes F++PermissionExposedRawGrid.blocks (PermissionExposedOrderedRaw.bound n F.length h p P dt+w_ h) (nrow h)
    (replies F g full j p P dt)
noncomputable def source (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):Input:=
  RawFamily.binarySource (by decide:7≤252) (PermissionExposedRawPostFile.dim F p P dt) (input F g full j p P dt)
theorem actual (g:∀u:Sample h,Geometry (core F u)) (other:∀u:Sample h,Geometry (query_ F u))
    (full:Sample h→Bool) (j p P dt:ℕ):
    input F g full j p P dt=PermissionExposedRawPostCore.input F other full j p P dt:=by
  have bytes_:replies F g full j p P dt=PermissionExposedOracleFrames.file F other full j p P dt:=
    funext (PermissionExposedNamedReply.file F g other full j p P dt)
  rw [input,PermissionExposedRawPostCore.input,bytes_]

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀x,Fintype.card (Fiber F x)≤3)→(∀c∈F,c.length≤3) →
      ∀(g:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p P dt:ℕ),
      let src:=source F g full j p P dt
      view (memory (Fields.bits (f src))) (RawFamily.outputBase src+addr F) (n+1)=
        BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,o,f,C,e,exec,arr⟩:=PermissionExposedRawPostFile.ordinary
  refine ⟨D,o,f,C,e,exec,?_⟩
  intro n F small three g full j p P dt
  let ge:=geometry_ F small three
  have same:source F g full j p P dt=PermissionExposedRawPostFile.source F ge full j p P dt:=
    congrArg (RawFamily.binarySource (by decide) (PermissionExposedRawPostFile.dim F p P dt)) (actual F g ge full j p P dt)
  dsimp only;rw [same];exact arr n F three ge full j p P dt

#print axioms ordinary
end Paper7.PermissionExposedNamedPost
