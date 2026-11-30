import Paper7.PermissionFixedNamedCNF
import Paper7.PermissionFixedHeaderReader
import Paper7.PermissionFixedShapeModels
import Paper7.AlgebraPermissionIndexedFile
import Paper7.AlgebraPermissionExposedSourceOrdinal

/-! The emitted prefix units are exactly the fixed-format pins in the
model bijection. Their Boolean signs are the supplied program and data. -/
namespace Paper7.PermissionFixedNamedBridge
open SharedCircuit DefinitionalCNF PermissionFixedShapeModels PermissionFixedShapeCircuit
open PermissionFixedNamedCNF CircuitEncoding PermissionFixedProgramBytes
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
structure Instance where
  publicCount:ℕ
  witnessCount:ℕ
  prog:Program (BoolGate (Fin (publicCount+witnessCount))) (publicCount+witnessCount)
  output:Fin (publicCount+witnessCount)
  data_:Fin publicCount→Bool
namespace Instance
def size (I:Instance):=I.publicCount+I.witnessCount
def public_ (I:Instance):=List.ofFn (headBits I.prog I.output I.data_)
def arity (I:Instance):=inputs_.eval (v I.size)
def buf (I:Instance):0<I.arity:=(zero_ I.publicCount I.witnessCount I.output).isLt
def space (I:Instance):I.public_.length≤I.arity:=by rw [public_,List.length_ofFn];exact (Nat.le_add_right _ I.witnessCount).trans_eq (allSlots _ _)
def circ (I:Instance) (C e:ℕ):Circuit (Fin I.arity):=named C e I.size
def base (I:Instance) (C e:ℕ):=PermissionFixedNamedCNF.core (I.circ C e) I.buf I.public_ I.space
def target (I:Instance) (C e:ℕ):=PermissionFixedPhaseCloning.formula (I.base C e)
noncomputable def count (I:Instance):=Nat.card {y:Fin I.witnessCount→Bool // I.prog.run (BoolGate.interpret (Fin.append I.data_ y)) I.output=true}
theorem same (I:Instance) (C e:ℕ):I.base C e=PermissionFixedShapeModels.numeric C e I.prog I.output I.data_:=by
  let c:=I.circ C e
  let s:=I.public_;let z:=headBits I.prog I.output I.data_
  have P:PermissionFixedNamedCNF.public_ c.gates s I.space=PermissionFixedPrefixPins.pins (four C e I.publicCount I.witnessCount I.output) (split_ _ _) z:=by
    apply List.ext_getElem
    · simp only [PermissionFixedNamedCNF.public_,PermissionFixedPrefixPins.pins,List.length_ofFn];exact List.length_ofFn
    · intro i hi hj;simp only [PermissionFixedNamedCNF.public_,PermissionFixedPrefixPins.pins,List.getElem_ofFn,Fin.getElem_fin]
      have l:i<s.length:=by simpa only [PermissionFixedNamedCNF.public_,List.length_ofFn] using hi
      have r:i<headCount I.publicCount I.witnessCount:=by simpa only [PermissionFixedPrefixPins.pins,List.length_ofFn] using hj
      have pin:s[i]=z ⟨i,r⟩:=by change (List.ofFn z)[i]'l=_;rw [List.getElem_ofFn]
      rw [pin];rfl
  exact congrArg (rename finSumFinEquiv) (congrArg (fun A=>PermissionFixedNamedCNF.gateRows c I.buf++A) P)
theorem named_fit (I:Instance) (C e:ℕ):
    I.arity≤(PermissionFixedRecordBytes.input (I.circ C e) I.public_).length:=by
  have g:I.arity≤(I.circ C e).gates:=by
    rw [circ,named,CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.expanded_gates]
    change I.arity≤_+18*(I.arity+1);omega
  exact g.trans (PermissionFixedHeaderReader.parsed (I.circ C e) I.public_).2.2.1
theorem fits {n:ℕ} (f:CNF (Fin n)) (used:Function.Surjective (CNFCloning.owner f)):n≤(PermissionIndexedFile.write f).length:=by
  have h:=Fintype.card_le_of_surjective _ used
  rw [Fintype.card_fin,PermissionDiagonalOrder.measured] at h
  let b:=PermissionIndexedFile.width n f.length
  have eq: (PermissionIndexedFile.write f).length=3*b+1+f.length+PermissionDiagonalOrder.total f*(b+2):=PermissionIndexedFile.length f
  rw [eq];exact h.trans ((Nat.le_mul_of_pos_right _ (by omega:0<b+2)).trans (Nat.le_add_left ..))
theorem counted:∃C e:ℕ,∀I:Instance,Nat.card {x//Holds (I.target C e) x}=I.count:=by
  obtain ⟨C,e,val⟩:=PermissionFixedShapeModels.original
  refine ⟨C,e,?_⟩;intro I;rw [target,same];exact val _ _ _ _ _
end Instance
#print axioms Instance.same
#print axioms Instance.counted
end Paper7.PermissionFixedNamedBridge

