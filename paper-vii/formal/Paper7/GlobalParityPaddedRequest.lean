import Paper7.GlobalParityFamilyRequest
import Paper7.NativeFamilySubcall
import Paper7.AlgebraPermissionExposedInputFile

/-! A compulsory zero final witness bit permits zero original private
width as well. The new bit is tested on the actual file and is excluded
from the relocated original machine's entire initial memory. -/
noncomputable section
namespace Paper7.GlobalParityPaddedRequest
open PermissionFixedPhysicalMap WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def last_ (P N:Term k):=P.plus N
def base_ (P N:Term k):=(last_ P N).plus (.constant 1)
def result_ (P N y:Term k):=(base_ P N).plus y
def args:Fin k→Term k:=Term.var
def machine (F:Family k) (P N y:Term k):Family k:=
 .seq (NativeFamilySubcall.code F args (last_ P N) (.constant 0) (base_ P N) y)
   (gateTemplate (result_ P N y) (last_ P N) (result_ P N y) (fun x b=>x && !b))
theorem value (F:Family k) (P N y:Term k) (v:Fin k→ℕ) (pre:List Bool) (pub:P.eval v=pre.length)
    (u:Fin (N.eval v+1)→Bool):
    let x:=fun i:Fin (N.eval v)=>u i.castSucc
    rows 0 (memory (pre++List.ofFn u)) ((machine F P N y).rows v) ((result_ P N y).eval v)=
      (rows 0 (memory (pre++List.ofFn x)) (F.rows v) (y.eval v) && !u (Fin.last _)):=by
  let x:=fun i:Fin (N.eval v)=>u i.castSucc
  let raw:=pre++List.ofFn x;let b:=u (Fin.last _);let a:=last_ P N;let d:=base_ P N;let o:=result_ P N y
  let m:=memory (pre++List.ofFn u)
  have old_:pre++List.ofFn u=raw++[b]:=by rw [List.ofFn_succ_last,List.append_assoc]
  have len:a.eval v=raw.length:=by rw [show a.eval v=P.eval v+N.eval v from rfl,pub];simp [raw]
  have fits :a.eval v<d.eval v:=Nat.lt_succ_self _
  have read_:view m 0 (a.eval v)=raw:=by
    change view (memory (pre++List.ofFn u)) 0 _=_;rw [old_,len];exact PermissionExposedInputFile.at_slice [] raw [b]
  have flag:m (a.eval v)=b:=by
    have word:view (memory (raw++[b])) raw.length 1=List.ofFn (fun _:Fin 1=>b):=by simpa only [List.append_nil,List.ofFn_succ,List.ofFn_zero] using PermissionExposedInputFile.at_slice raw [b] []
    have one:=view_field _ _ _ (fun _:Fin 1=>b) word 0
    change memory (pre++List.ofFn u) _=b
    rw [old_,len];simpa only [Fin.val_zero,Nat.add_zero] using one
  let call:=NativeFamilySubcall.code F args a (.constant 0) d y
  let m1:=rows 0 m (call.rows v)
  obtain ⟨saved,at_⟩:=NativeFamilySubcall.value F args a (.constant 0) d y v m raw len (by change 0+a.eval v≤d.eval v;omega) read_
  have good:m1 (o.eval v)=rows 0 (memory raw) (F.rows v) (y.eval v):=at_ _ (NativeFamilySubcall.live_bound F args a y v)
  have mark:m1 (a.eval v)=b:=(saved _ fits).trans flag
  have f:=(ResidueVerdict.singleton o a o (fun j l=>j && !l) v m1).1
  simp only [machine,Family.rows,rows_append];exact f.trans (congrArg₂ (fun j l=>j && !l) good mark)
def wordEquiv {n:ℕ} (p:(Fin n→Bool)→Bool):
    {u:Fin (n+1)→Bool//(p (fun i=>u i.castSucc) && !u (Fin.last n))=true}≃{x:Fin n→Bool//p x=true} where
  toFun u:=⟨_,(Bool.and_eq_true_iff.mp u.property).1⟩
  invFun x:=⟨Fin.lastCases false x.val,by simp [x.property]⟩
  left_inv u:=by
    apply Subtype.ext;funext i;refine Fin.lastCases ?_ (fun j=>?_) i
    · have m: u.val (Fin.last n)=false:=by simpa using (Bool.and_eq_true_iff.mp u.property).2
      simp [m]
    · simp
  right_inv x:=by apply Subtype.ext;funext i;simp
structure Public (P:Term k) where
  v:Fin k→ℕ
  pre:List Bool
  exact_:P.eval v=pre.length
def sourceFile {P:Term k} (hk:k≤123) (I:Public P):=NativeBoolean.ParameterStream.binarySource hk I.v I.pre
theorem requested (F:Family k) (hk:k≤123) (P N y:Term k):∃file:Public P→Input,Computed (sourceFile hk) file ∧
    ∀I,GlobalParityWholeRequest.Answers (file I) (Nat.card {x:Fin (N.eval I.v)→Bool//
       rows 0 (memory (I.pre++List.ofFn x)) (F.rows I.v) (y.eval I.v)=true}):=by
  let NN:=N.plus (.constant 1)
  let public_ (I:Public P):GlobalParityFamilyRequest.Public NN:=⟨I.v,I.pre,Nat.zero_lt_succ _⟩
  obtain ⟨q,⟨D,o,C,e,m⟩,yes⟩:=GlobalParityFamilyRequest.requested (machine F P N y) hk NN (result_ P N y)
  refine ⟨q∘public_,⟨D,o,C,e,fun I=>m (public_ I)⟩,?_⟩;intro I
  let p:=fun x:Fin (N.eval I.v)→Bool=>rows 0 (memory (I.pre++List.ofFn x)) (F.rows I.v) (y.eval I.v)
  have eq:GlobalParityFamilyRequest.count (machine F P N y) NN (result_ P N y) (public_ I)=Nat.card {x//p x=true}:=by
    refine (Nat.card_congr ?_).trans (Nat.card_congr (wordEquiv p))
    apply Equiv.subtypeEquivRight;intro u
    exact (congrArg (·=true) (value F P N y I.v I.pre I.exact_ u)).to_iff
  rw [←eq];exact yes _
#print axioms requested
end Paper7.GlobalParityPaddedRequest
end
