import Paper7.AlgebraPermissionExposedReplySlice
import Paper7.CircuitLanguageFamilyFileTransducer
import Paper7.NativeBooleanBinaryCode

/-! A standard physical postprocessor emits only the occupied answer
bits, including all leading zeros. It measures both unary delimiters
in the real file and returns its standard output head to zero. -/
namespace Paper7.PermissionExposedReplyPair
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages ResidueSlices PermissionExposedReplySlice

def L:Term 1:=.var 0
def dst:Term 1:=((Term.constant 4).times L).plus (.constant 4)
def offset (s:Term d):=(s.plus (.constant 1)).plus s
def body_:Family 2:=PermissionExposedReplySlice.program L.up (offset (index 1)) dst.up
def family:Family 1:=NativeOneHotParameter.code body_ (L.plus (.constant 1)) (kept L dst)
  (test (.constant 0) (index 1))
def ports:=NativeMeasuredSlice.selection L dst
def result (x:Input):=Fields.word (FamilyFile.original family ports x)
private theorem device (P:Family 1) (sel:FamilyFile.Selection 1):
    ∃D:Decider,∃o:Fin D.k,∃C e:ℕ,PrintsWithin D o
      (fun x=>Fields.word (FamilyFile.original P sel x)) (fun l=>C*(l+1)^e):=by
  obtain ⟨C,e,h⟩:=FamilyFile.files P sel
  exact ⟨FamilyFile.transducer P sel,FamilyFile.output P sel,C,e,h⟩
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,PrintsWithin D o result (fun l=>C*(l+1)^e):=device family ports

theorem evaluated (x:Input) (s w:ℕ) (sx:s≤x.1) (wx:w≤x.1)
    (source:Head (memory (Fields.bits x)) 0 s) (answer:Head (memory (Fields.bits x)) (s+1+s) w):
    Fields.bits (result x)=view (memory (Fields.bits x)) (s+1+s+w+1) w:=by
  let v:Fin 1→ℕ:=fun _=>x.1;let u:=extend v s;let m:=memory (Fields.bits x)
  let mid:=rows 0 m (body_.rows u);let out:=rows 0 m (family.rows v)
  let base:=(kept L dst).eval v
  have l:L.eval v=x.1:=rfl
  have d:dst.eval v=4*x.1+4:=by change ((Term.constant 4).times L).eval v+4=_;rw [Term.times_value];rfl
  have p:(offset (index 1)).eval u=s+1+s:=by
    change (index 1).eval u+1+(index 1).eval u=_;rw [index_eval]
  have len:L.up.eval u=x.1:=(Term.lifted ..).trans l
  have begin_:dst.up.eval u=dst.eval v:=Term.lifted ..
  obtain ⟨flags,data⟩:=PermissionExposedReplySlice.evaluated L.up (offset (index 1)) dst.up u m w (by rw [len];exact wx)
    (by rw [p,len,begin_,d];omega) (by rw [p];exact answer)
  rw [len,begin_] at flags
  rw [len,begin_,p] at data
  have bound:dst.eval v+(L.eval v+L.eval v)<(NativeOneHotParameter.flagBase body_ (L.plus (.constant 1)) (kept L dst)).eval v:=
    NativeFieldChoice.live_bound body_ (L.plus (.constant 1)) (kept L dst) v
  have run:=NativeOneHotParameter.chosen body_ (L.plus (.constant 1)) (kept L dst) (test (.constant 0) (index 1)) v m s
    (by change s<x.1+1;omega) (by
      intro j hj;apply safe;rw [index_eval];change 0+j<_;change x.1+1>j at hj;rw [l,d] at bound;omega)
    (by intro j _;apply Bool.eq_iff_iff.mpr;rw [PermissionExposedReplySlice.tested,index_eval,decide_eq_true_eq]
        change Head m 0 j ↔ j=s;exact ⟨fun h=>unique h source,fun eq=>eq ▸ source⟩)
  have f (i:ℕ) (hi:i<L.eval v):out (dst.eval v+i:ℕ)=decide (i<w):=
    (run _ (by omega)).trans (flags i (l ▸ hi))
  have window:view out (dst.eval v+L.eval v) w=view mid (dst.eval v+L.eval v) w:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i;exact run _ (by have:=i.isLt;omega)
  rw [result,Fields.bits_word,FamilyFile.original,FamilyFile.result]
  change Guarded.fields out 0 ((NativeMeasuredSlice.selection L dst).pairs v)=_
  rw [NativeMeasuredSlice.readout L dst v out w (l ▸ wx) f,window,l]
  exact data

#print axioms evaluated
end Paper7.PermissionExposedReplyPair
