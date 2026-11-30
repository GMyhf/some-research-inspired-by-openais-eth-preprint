import Paper7.AlgebraPermissionExposedBitQueries
import Paper7.AlgebraPermissionExposedDeclaredEnvelope
import Paper7.AlgebraPermissionExposedDeclaredBatch

/-! With one charged declaration per variable, both actual machines
and the complete source-size polynomial are uniform over all signed
formulas, without a density assumption on the occurring variables. -/
namespace Paper7.PermissionExposedDeclaredReduction
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedDoubleWire PermissionExposedDoubleSource
  PermissionExposedPairStream PermissionExposedSourceFlags WordSimulation.MultiTape CounterCode.Stmt.Emitter
  Interpreter CircuitLanguages Preparation ReductionLanguages PermissionExposedGeometry PermissionTransferRank
  PermissionExposedNativeQueries PermissionExposedNamedIncidence
open scoped Classical

theorem issued (p P dt:ℕ):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
      Fields.bits (f (PermissionExposedAutomaticLayout.source F))=(PermissionExposedBitQueries.batch F small three p P dt).flatMap wire:=by
  let H:=PermissionExposedBitPacket.program p P dt
  let s:=PermissionExposedBitPacket.start p P dt
  let k:=PermissionExposedBitPacket.length_ p P dt
  let b:=PermissionExposedDeclaredBatch.bound
  obtain ⟨D,o,f,C,e,run,extract⟩:=PermissionExposedPairFilter.selected_file (program H s k b) (by decide)
    (PermissionExposedBatchSource.startT b) (countT k b)
  refine ⟨D,o,f,C,e,run,?_⟩;intro n F small three
  let v:=PermissionExposedAutomaticLayout.dim F;let a:=b.eval v;let ps:=slots F a H s k
  obtain ⟨w,m⟩:=PermissionBareHeader.limits F
  have eq:a=(write F).length+n:=rfl
  have dims:∀i,v i≤a:=by
    intro i;rw [eq];fin_cases i
    · exact w.le.trans (Nat.le_add_right ..)
    · exact m.trans (Nat.le_add_right ..)
    · exact Nat.le_add_right ..
    · exact Nat.le_add_left ..
  obtain ⟨size,seen,data⟩:=computed F three H s k b v ⟨rfl,rfl,rfl,rfl⟩ dims
  have value:=extract v (write F) ps (size.trans (count_eval k b v).symm)
    (by rw [PermissionExposedBatchSource.start_eval];exact seen)
  exact value.trans (data.trans (congrArg (List.flatMap wire) (PermissionExposedBitQueries.generated F small three p P dt)))

theorem ordinary (p P dt:ℕ):∃D:Decider,∃d:Fin D.k,∃pre:Input→Input,∃E:Decider,∃e:Fin E.k,∃post:Input→Input,
    ∃A b C s K r:ℕ,PrintsWithin D d pre (fun z=>A*(z+1)^b) ∧ PrintsWithin E e post (fun z=>C*(z+1)^s) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
      let x:=PermissionExposedAutomaticLayout.source F
      Fields.bits (pre x)=(PermissionExposedBitQueries.batch F small three p P dt).flatMap wire ∧
      ∀(full:Sample (Fintype.card (Position F))→Bool) (j:ℕ),
      let y:=PermissionExposedResponseSource.source F (geometry F small three) full j p P dt
      y.1≤K*(x.1+1)^r ∧ Fields.bits (post y)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,d,pre,A,b,time,queries⟩:=issued p P dt
  obtain ⟨E,e,post,C,s,clock,decode⟩:=PermissionExposedResponseFile.ordinary
  obtain ⟨K,r,fee⟩:=PermissionExposedDeclaredEnvelope.polynomial p P dt
  refine ⟨D,d,pre,E,e,post,A,b,C,s,K,r,time,clock,?_⟩
  intro n F small three
  refine ⟨queries n F small three,?_⟩;intro full j
  exact ⟨(PermissionExposedDeclaredEnvelope.charged F (geometry F small three) full j p P dt).trans (fee _),
    decode n F small three _ full j p P dt⟩

#print axioms ordinary
end Paper7.PermissionExposedDeclaredReduction
