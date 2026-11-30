import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.AlgebraPermissionExposedNamedPost

/-! The returned ordinary file consists of precisely the original
n+1 count bits. The full terminal RAM, saved source, address and
length fields are physically discarded. -/
set_option maxHeartbeats 1900000
namespace Paper7.PermissionExposedNamedCount
open DefinitionalCNF CNFCloning PermissionExposedNamedIncidence PermissionExposedGeometry PermissionTransferRank
  PermissionExposedRawPostFile PermissionExposedOrderedReplies PermissionExposedOriginalCount
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical Matrix

def args:Fin 4→Term 7:=![PermissionExposedRawPostFile.B,PermissionExposedRawPostFile.M,PermissionExposedRawPostFile.L,PermissionExposedRawPostFile.X]
def answer:Term 7:=Family.Window.term args PermissionExposedPostState.answerT
def width_:Term 7:=PermissionExposedRawPostFile.X.plus (.constant 1)
theorem located {n:ℕ} (F:CNF (Fin n)) (p H dt:ℕ):answer.eval (PermissionExposedRawPostFile.dim F p H dt)=addr F:=by
  rw [answer,Family.Window.term_value]
  change PermissionExposedOriginalCount.dstT.eval (PermissionExposedOriginalCount.dim F)+
    (PermissionExposedSourceFlags.X.times PermissionExposedOriginalCount.W).eval (PermissionExposedOriginalCount.dim F)=_
  rw [Term.times_value];rfl

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀a,Fintype.card (Fiber F a)≤3)→(∀c∈F,c.length≤3) →
      ∀(geo:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ),
        Fields.bits (f (PermissionExposedNamedPost.source F geo full j p H dt))=
          BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,o,f,C,e,printer,value⟩:=PermissionExposedSliceFile.ordinary PermissionExposedRawPostFile.family (by decide) answer width_
  refine ⟨D,o,f,C,e,printer,?_⟩
  intro n F small three geo full j p H dt
  let other:=geometry_ F small three
  let v:=PermissionExposedRawPostFile.dim F p H dt
  have initial:=PermissionExposedNamedPost.actual F geo other full j p H dt
  have out:=value v (PermissionExposedNamedPost.input F geo full j p H dt)
  apply out.trans
  rw [initial,located]
  exact PermissionExposedRawPostFile.computed F three other full j p H dt

#print axioms ordinary
end Paper7.PermissionExposedNamedCount
