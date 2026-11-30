import Paper7.PermissionFixedTotalHost
import Paper7.PermissionRightIndexedReading

/-! The chronological port numbers of the actual right-endpoint file
and its single returned scalar use the identical regular core. -/
namespace Paper7.PermissionFixedTotalReduction
open PermissionFixedTotalModels PermissionFixedTotalHost PermissionFixedPhysicalMap PermissionFixedTotalModels.Instance
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages DefinitionalCNF
noncomputable section
theorem original:∃C e:ℕ,Computed raw (host C e) ∧
    ∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin M o f (fun l=>K*(l+1)^d) ∧
    ∀(I:Instance) (full:Bool) (rank p H dt:ℕ),let F:=I.target C e
      let q:=PermissionRightIndexedReading.precision F p H dt
      let z:=PermissionRightIndexedReading.value F full rank p H dt
      Fields.bits (f (PermissionRightFile.input (PermissionRightIndexedReading.exponent F) q
        (PermissionRightIndexedReading.shift F full) I.w z))=BitStream.low (I.w+1) I.count []:=by
  obtain ⟨C,e,forward,count⟩:=PermissionFixedTotalHost.original
  obtain ⟨M,o,f,K,d,poly,reads⟩:=PermissionRightOriginal.ordinary
  refine ⟨C,e,forward,M,o,f,K,d,poly,?_⟩;intro I full rank p H dt
  have ws:I.w≤I.arity:=(Nat.le_add_left _ _).trans_eq (PermissionFixedShapeModels.allSlots ..)
  have input:I.w≤I.arity+(I.circ C e).gates:=ws.trans (Nat.le_add_right ..)
  have size:I.w≤(I.arity+(I.circ C e).gates)*(PermissionDiagonalOrder.total (I.base C e)+1):=
    input.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have actual:=PermissionRightIndexedReading.original (I.target C e) f reads (PermissionFixedPhaseDegree.used (I.base C e)) full rank p H dt I.w size
  dsimp only;exact actual.trans (congrArg (fun n=>BitStream.low (I.w+1) n []) (count I))
theorem malformed:∃C e:ℕ,Computed raw (host C e) ∧ ∀I:Instance,(¬PermissionFixedSyntax.Legal I.desc)→
    Nat.card {x//Holds (I.target C e) x}=0:=by
  obtain ⟨C,e,forward,count⟩:=PermissionFixedTotalHost.original
  exact ⟨C,e,forward,fun I h=>(count I).trans (I.no_bad h)⟩
#print axioms malformed
#print axioms original
end
end Paper7.PermissionFixedTotalReduction

