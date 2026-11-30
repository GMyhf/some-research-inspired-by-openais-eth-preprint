import Paper7.PermissionFixedTotalCircuit
import Paper7.PermissionFixedNamedBridge

/-! All fixed-length compact descriptions, including malformed ones, in the
same physical named core. Prefix sign rows have one extension for each
accepted assignment of the trailing free inputs. -/
namespace Paper7.PermissionFixedTotalModels
open SharedCircuit DefinitionalCNF CircuitEncoding PermissionFixedSyntax PermissionFixedTotalCircuit
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation
open PermissionFixedShapeCircuit (v inputs_ input_size size_)
open PermissionFixedShapeModels (headCount allSlots split_)
open scoped Classical
structure Instance where
  a:ℕ
  w:ℕ
  desc:Desc (a+w)
  data_:Fin a→Bool
namespace Instance
def s (I:Instance):=I.a+I.w
def head_ (I:Instance):Fin (headCount I.a I.w)→Bool:=
  Fin.append (fun j:Fin ((I.s+1)*UniversalCodec.width I.s)=>let z:=finProdFinEquiv.symm j;I.desc z.1 z.2) I.data_
def public_ (I:Instance):=List.ofFn I.head_
def arity (I:Instance):=inputs_.eval (v I.s)
theorem buf (I:Instance):0<I.arity:=by
  have h:0<UniversalCodec.width I.s:=Nat.clog_pos (by decide) (by omega)
  rw [arity,input_size];unfold size_;exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) h) _
theorem space (I:Instance):I.public_.length≤I.arity:=by rw [public_,List.length_ofFn];exact (Nat.le_add_right _ I.w).trans_eq (allSlots _ _)
def circ (I:Instance) (C e:ℕ):Circuit (Fin I.arity):=named C e I.s
def base (I:Instance) (C e:ℕ):=PermissionFixedNamedCNF.core (I.circ C e) I.buf I.public_ I.space
def target (I:Instance) (C e:ℕ):=PermissionFixedPhaseCloning.formula (I.base C e)
noncomputable def count (I:Instance):=Nat.card {y:Fin I.w→Bool // PermissionFixedTotalMachine.witness I.desc (Fin.append I.data_ y)}
theorem named_fit (I:Instance) (C e:ℕ):I.arity≤(PermissionFixedRecordBytes.input (I.circ C e) I.public_).length:=by
  have g:I.arity≤(I.circ C e).gates:=by
    rw [circ,named,CountCompiler.ExactWidth.Named.expanded_gates]
    change I.arity≤_+18*(I.arity+1);omega
  exact g.trans (PermissionFixedHeaderReader.parsed (I.circ C e) I.public_).2.2.1
def four (I:Instance) (C e:ℕ):=PermissionFixedBinaryRows.circuit (PermissionFixedGateNumbers.zeroInput I.buf) (I.circ C e)
theorem same (I:Instance) (C e:ℕ):I.base C e=rename finSumFinEquiv (PermissionFixedPrefixPins.core (I.four C e) (split_ I.a I.w) I.head_):=by
  let c:=I.circ C e;let z:=I.head_
  have eq:PermissionFixedNamedCNF.public_ c.gates I.public_ I.space=PermissionFixedPrefixPins.pins (I.four C e) (split_ I.a I.w) z:=by
    apply List.ext_getElem
    · simp only [PermissionFixedNamedCNF.public_,PermissionFixedPrefixPins.pins,List.length_ofFn];exact List.length_ofFn
    · intro i hi hj;simp only [PermissionFixedNamedCNF.public_,PermissionFixedPrefixPins.pins,List.getElem_ofFn,Fin.getElem_fin]
      have l:i<I.public_.length:=by simpa only [PermissionFixedNamedCNF.public_,List.length_ofFn] using hi
      have r:i<headCount I.a I.w:=by simpa only [PermissionFixedPrefixPins.pins,List.length_ofFn] using hj
      have pin:I.public_[i]=z ⟨i,r⟩:=by change (List.ofFn z)[i]'l=_;rw [List.getElem_ofFn]
      rw [pin];rfl
  exact congrArg (rename finSumFinEquiv) (congrArg (fun A=>PermissionFixedNamedCNF.gateRows c I.buf++A) eq)
theorem data_held (I:Instance) (y:Fin I.w→Bool):
    PermissionFixedPrefixPins.assignment (split_ I.a I.w) I.head_ y=ports I.desc (Fin.append I.data_ y):=by
  apply List.ofFn_inj.mp
  have left_:List.ofFn (PermissionFixedPrefixPins.assignment (split_ I.a I.w) I.head_ y)=List.ofFn (Fin.append I.head_ y):=
    (List.ofFn_congr (allSlots I.a I.w) (Fin.append I.head_ y)).symm
  rw [left_,real_ports,List.ofFn_fin_append,head_,List.ofFn_fin_append,PermissionFixedProgramBytes.file,List.ofFn_fin_append,List.append_assoc];rfl
theorem counted:∃C e:ℕ,∀I:Instance,Nat.card {x//Holds (I.target C e) x}=I.count:=by
  obtain ⟨C,e,accept⟩:=PermissionFixedTotalCircuit.original
  refine ⟨C,e,?_⟩;intro I
  let h:=PermissionFixedPrefixPins.core (I.four C e) (split_ I.a I.w) I.head_
  have back:{f //Holds (rename finSumFinEquiv h) f}≃{g//Holds h g}:=
    Equiv.subtypeEquiv (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)
  rw [target,PermissionFixedPhaseCloning.count_,I.same]
  refine (Nat.card_congr back).trans ((Nat.card_congr (PermissionFixedPrefixPins.models (I.four C e) (split_ I.a I.w) I.head_)).trans ?_)
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  rw [I.data_held,show (I.four C e).eval _=(named C e I.s).eval _ from PermissionFixedBinaryRows.value _ _ _,accept]
  exact decide_eq_true_iff
theorem no_bad (I:Instance) (bad:¬Legal I.desc):I.count=0:=by
  let M:={y:Fin I.w→Bool//PermissionFixedTotalMachine.witness I.desc (Fin.append I.data_ y)}
  haveI:IsEmpty M:=⟨fun z=>by obtain ⟨p,o,h,_⟩:=z.property;exact bad ⟨p,o,h⟩⟩
  exact Nat.card_of_isEmpty
end Instance
#print axioms Instance.counted
#print axioms Instance.no_bad
end Paper7.PermissionFixedTotalModels
