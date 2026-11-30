import Paper7.AlgebraPermissionFixedInterpreter
import Paper7.NativeBinaryPrefixMemory
import Paper7.CircuitLanguageResidueSlices

/-! The compact fixed interpreter consumes the original ordered binary
code rows followed by public instance and free witness coordinates. -/
namespace Paper7.PermissionFixedProgramBytes
open WordSimulation.MultiTape NativeBinary CircuitLanguages.Preparation
open SharedCircuit UniversalCodec UniversalSemantics
def text (s b:ℕ) (d:Fin (s+1)→Fin b→Bool):List Bool:=
  List.ofFn (fun k:Fin ((s+1)*b)=>let p:=finProdFinEquiv.symm k;d p.1 p.2)
def file (s b:ℕ) (d:Fin (s+1)→Fin b→Bool) (x:Fin s→Bool):=text s b d++List.ofFn x
theorem length_ (s b:ℕ) (d:Fin (s+1)→Fin b→Bool):(text s b d).length=(s+1)*b:=by simp [text]
theorem code_ (s b:ℕ) (d:Fin (s+1)→Fin b→Bool) (x:Fin s→Bool) (i:Fin (s+1)):
    ResidueSlices.number (memory (file s b d x)) (i.val*b) b=FiniteThreshold.number (d i):=by
  apply congrArg FiniteThreshold.number;funext j
  let k:=finProdFinEquiv (i,j)
  have kv:k.val=i.val*b+j.val:=by change j.val+b*i.val=i.val*b+j.val;ring
  have read_:=memory_at (text s b d) ⟨k.val,k.isLt.trans_eq (length_ ..).symm⟩
  change memory (text s b d++List.ofFn x) (i.val*b+j.val:ℕ)=_
  rw [←kv,prefix_memory _ _ _ (k.isLt.trans_eq (length_ ..).symm),read_]
  simp only [text,List.get_eq_getElem,List.getElem_ofFn];change d (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 _=_
  rw [Equiv.symm_apply_apply]
theorem input_ (s b:ℕ) (d:Fin (s+1)→Fin b→Bool) (x:Fin s→Bool) (j:Fin s):
    memory (file s b d x) ((s+1)*b+j.val:ℕ)=x j:=by
  rw [file,←length_ s b d,suffix_memory]
  have h:=memory_at (List.ofFn x) ⟨j.val,by simpa only [List.length_ofFn] using j.isLt⟩
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using h
def actual {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):=
  file s (width s) (fun i=>UniversalOutput.description p o i.val) x
theorem real_rows {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool) (i:Fin (s+1)):
    ResidueSlices.number (memory (actual p o x)) (i.val*width s) (width s)=
      FiniteThreshold.number (UniversalOutput.description p o i.val):=code_ .. 

#print axioms real_rows
end Paper7.PermissionFixedProgramBytes
