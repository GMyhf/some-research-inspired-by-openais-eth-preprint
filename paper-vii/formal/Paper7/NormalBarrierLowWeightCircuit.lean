import Paper7.NormalBarrierLowWeightStates
import Paper7.NormalBarrierLowWeightPivot
import Paper7.CircuitLanguageExplicitVerifier
import Paper7.WordMultiTapeFamilyWindow
import Paper7.NativeBinaryMemory

namespace Paper7.NormalBarrier.LowWeight.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding NativeBinary ResidueSegments

def sourceFile (C:Circuit (Fin w)):=bytes (ExplicitFile.word C) []
def inputs (w:ℕ) (bs:List Bool):Fin w→Bool:=fun j=>bit bs j.val
theorem inputs_file (bs:List Bool) (n:ℕ) (hw:bs.length=n):List.ofFn (inputs n bs)=bs:=by
  subst n;refine Eq.trans (congrArg List.ofFn (show inputs bs.length bs=bs.get from ?_)) (List.ofFn_get bs)
  funext i;simp [inputs,bit]
def baseProgram:Family 1:=
  let N:Term 1:=.var 0
  ExplicitFile.search true ExplicitFile.axes N N (ExplicitFile.zero_ (.constant 0))
def consult (n:Term k):Family k:=Family.Window.place baseProgram (fun _=>n) (.constant 2)

theorem actual_value (z:Input):
    let r:=Streaming.sym false (Fields.bits z)
    ExplicitFile.searchValue true z.1 r ExplicitFile.axes (ExplicitFile.zero_ 0)=
      FamilyDecision.answer (ExplicitFile.verifierProgram true) z:=by
  let N:Term 1:=.var 0;let v:Fin 1→ℕ:=fun _=>z.1;let r:=Streaming.sym false (Fields.bits z)
  have h:=ExplicitFile.search_ok true ExplicitFile.axes N N (ExplicitFile.zero_ (.constant 0)) v r le_rfl
  have value_:ResidueVerdict.Works z.1 (ExplicitFile.verifierProgram true) (.constant 0) v r
      (ExplicitFile.searchValue true z.1 r ExplicitFile.axes (ExplicitFile.zero_ 0)):=by
    apply ResidueVerdict.back;intro m src;exact ⟨(h m src).1,fun i hi=>by change i<0 at hi;omega⟩
  exact ((value_ r (fun _ _=>rfl)).1).symm

set_option maxRecDepth 5000 in
theorem checked (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:Circuit (Fin w)) (bs:List Bool)
    (hw:bs.length=w) (len:n.eval v=(sourceFile C).length+w)
    (code:∀i<(sourceFile C).length,m (2+i:ℕ)=bit (sourceFile C) i)
    (mask:∀i<w,m (2+(sourceFile C).length+i:ℕ)=bit bs i):
    let out:=rows 0 m ((consult n).rows v)
    out (2+n.eval v:ℕ)=C.eval (inputs w bs) ∧ agree (2+n.eval v) out m:=by
  let x:=inputs w bs
  let z:=pair (Fields.word (ExplicitFile.word C)) x
  let raw:=Streaming.sym false (Fields.bits z)
  let rel:ℤ→Bool:=fun j=>m (2+j)
  have packed:Fields.bits z=sourceFile C++bs:=by
    rw [ShortWitness.original_pair,Fields.bits_word]
    simp only [x,sourceFile,bytes,List.append_nil,List.append_assoc,inputs_file bs w hw]
    rfl
  have size_:z.1=n.eval v:=by
    have q:=congrArg List.length packed
    simp only [Fields.bits,List.length_ofFn,List.length_append] at q;omega
  have sub:agree (n.eval v) rel raw:=by
    intro i hi
    change m (2+(i:ℤ))=Streaming.sym false (Fields.bits z) i
    rw [packed]
    have rd:Streaming.sym false (sourceFile C++bs) i=bit (sourceFile C++bs) i:=by simp [Streaming.sym,bit]
    rw [rd]
    by_cases lt:i<(sourceFile C).length
    · simp only [bit,List.getElem?_append_left lt];exact code i lt
    · have le_ : (sourceFile C).length ≤ i := Nat.le_of_not_gt lt
      simp only [bit,List.getElem?_append_right le_]
      have same:2+(sourceFile C).length+(i-(sourceFile C).length)=2+i:=by omega
      have b:=mask (i-(sourceFile C).length) (by omega)
      rwa [same] at b
  let u:Fin 1→ℕ:=fun _=>n.eval v
  let N:Term 1:=.var 0
  have dat:=ExplicitFile.search_ok true ExplicitFile.axes N N (ExplicitFile.zero_ (.constant 0)) u raw le_rfl rel sub
  have join:=Family.Window.run_exact baseProgram (fun _=>n) (.constant 2) v m rel
    (fun i=>by change m ((2+i:ℕ):ℤ)=m (2+(i:ℤ));rw [Nat.cast_add];rfl)
  have aligns:ExplicitFile.searchValue true (n.eval v) raw ExplicitFile.axes (ExplicitFile.zero_ 0)=C.eval x:=by
    rw [←size_,actual_value]
    exact Bool.eq_iff_iff.mpr ((ExplicitFile.observed true z).symm.trans (ExplicitFile.exact C x))
  refine ⟨(join.1 (n.eval v)).trans (dat.1.trans aligns),?_⟩
  intro j hj
  by_cases low:j<2
  · exact join.2 j low
  · have rec_:2+(j-2)=j:=by omega
    have h:= (join.1 (j-2)).trans (dat.2 (j-2) (by change j-2<n.eval v;omega))
    change rows 0 m ((consult n).rows v) (2+(j-2):ℕ)=m (2+((j-2:ℕ):ℤ)) at h
    exact (rec_ ▸ h).trans (congrArg m (by omega))

end Paper7.NormalBarrier.LowWeight.Physical
#print axioms Paper7.NormalBarrier.LowWeight.Physical.checked

