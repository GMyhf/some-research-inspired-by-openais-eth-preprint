import Paper7.GlobalParityWholeRequest
import Paper7.PermissionFixedIndexedPrinter
import Paper7.PermissionFixedNamedBridge
import Paper7.PermissionFixedTotalCircuit

/-! A named circuit with all witness pins free gives a single actual
positive-rule request. Its definitional gates and all phase copies have
unique extensions, including constant and unused gate records. -/
noncomputable section
namespace Paper7.GlobalParityNamedRequest
open CircuitEncoding DefinitionalCNF PermissionFixedFullRecord PermissionFixedPhysicalMap
open PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
def ready (c:Circuit (Fin w)) (pos:0<w):Instance:=
  ⟨_,encoded c pos [] (by simp),PermissionFixedPhaseDegree.three _ (PermissionFixedNamedCNF.arity c pos [] _)⟩
theorem bound (c:Circuit (Fin w)) (pos:0<w):(ready c pos).Bounded:=
  PermissionFixedNamedBridge.Instance.fits _ (PermissionFixedPhaseDegree.used _)
theorem counted (c:Circuit (Fin w)) (pos:0<w):
    Nat.card {x//Holds (ready c pos).f x}=Nat.card {x:Fin w→Bool//c.eval x=true}:=by
  let d:=PermissionFixedBinaryRows.circuit (PermissionFixedGateNumbers.zeroInput pos) c
  let f:=PermissionFixedNamedCNF.core c pos [] (by simp)
  have empty_:PermissionFixedNamedCNF.public_ (w:=w) c.gates [] (by simp)=[]:=rfl
  have eq:f=rename finSumFinEquiv (CircuitEncoding.formula d):=by
    unfold f PermissionFixedNamedCNF.core;rw [empty_,List.append_nil];rfl
  have back:{x//Holds (rename finSumFinEquiv (CircuitEncoding.formula d)) x}≃{y//Holds (CircuitEncoding.formula d) y}:=
    Equiv.subtypeEquiv (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)
  change Nat.card {x//Holds (PermissionFixedPhaseCloning.formula f) x}=_
  rw [PermissionFixedPhaseCloning.count_ f,eq]
  refine (Nat.card_congr back).trans ((Nat.card_congr (CircuitEncoding.solutionEquiv d)).trans ?_)
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro x
  exact (congrArg (·=true) (PermissionFixedBinaryRows.value _ c x)).to_iff
structure Source where
  n:ℕ
  circ:Circuit (Fin n)
  positive:0<n
  fits:n≤(Code.write circ).length
def src (I:Source):=Fields.word (Code.write I.circ)
theorem requested:∃f:Source→Input,Computed src f ∧
    ∀I,GlobalParityWholeRequest.Answers (f I) (Nat.card {x:Fin I.n→Bool//I.circ.eval x=true}):=by
  let J:=fun I:Source=>ready I.circ I.positive
  obtain ⟨M,o,w,C,e,m,h⟩:=PermissionFixedIndexedPrinter.original
  have first:Computed src (fun I=>(J I).source):=by
    apply from_total _ _ M o w C e m;intro I
    simpa only [PermissionFixedRecordBytes.input,List.append_nil,src,J,ready,Instance.source] using
      h I.n I.circ I.positive [] (by simp) (by simpa [PermissionFixedRecordBytes.input] using I.fits)
  obtain ⟨q,_,⟨D,p,A,d,k⟩,yes⟩:=GlobalParityWholeRequest.original
  refine ⟨fun I=>q (J I),compose first ⟨D,p,A,d,fun I=>k ⟨J I,bound ..⟩⟩,?_⟩
  intro I;rw [←counted I.circ I.positive];exact yes _
#print axioms requested
end Paper7.GlobalParityNamedRequest
end
