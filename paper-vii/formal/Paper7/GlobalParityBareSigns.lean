import Paper7.GlobalParitySignDimensions

/-! The source's own single-bit tape supplies every live sign. The
transducer plants true and false after the last genuine data cell;
the measured parameters use the same input length as the actual bytes. -/
namespace Paper7.GlobalParityBareSigns
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open DNNF.Explicit.PinnedFile
def env (d:ℕ):Fin 3→ℕ:=extend (extend (fun _:Fin 1=>GlobalParitySignDimensions.length_ d) d) (Nat.clog 2 (d+2))
def ram (x:Input):=writeRow 0 (Streaming.sym false (Fields.bits x)) (constantRow x.1 true)
def source (p:ReadPlan 3):Source 1:=combine (only (Static.constant lengthTerm true)) (GlobalParitySignDimensions.unique lengthTerm p).asSource
theorem with_seed (p:ReadPlan 1) (x:Input):
    Raw.original (combine (only (Static.constant lengthTerm true)) p.asSource) x =
      p.bits (fun _=>x.1) (ram x):=by
  let v:Fin 1→ℕ:=fun _=>x.1;let m:=Streaming.sym false (Fields.bits x)
  have seed:PackedLog.Reply.PublicFile.result ((only (Static.constant lengthTerm true)).chunks v) m=(ram x,[]):=rfl
  have back:=ReadPlan.read_all p v (ram x)
  change (PackedLog.Reply.PublicFile.result ((only (Static.constant lengthTerm true)).chunks v++p.asSource.chunks v) m).2=_
  rw [joined,seed];exact congrArg Prod.snd back
theorem read (p:ReadPlan 3) (x:Input) (dim:x.1=GlobalParitySignDimensions.length_ d):
    Raw.original (source p) x=p.bits (env d) (ram x):=by
  let v:Fin 1→ℕ:=fun _=>x.1
  rw [source,with_seed,GlobalParitySignDimensions.exact_ _ _ v _ (show lengthTerm.eval v=GlobalParitySignDimensions.length_ d from dim)]
  unfold v env;rw [dim]
theorem cells (x:Input):ram x x.1=true ∧ ram x (x.1+1:ℕ)=false ∧ ∀i:Fin x.1,ram x i.val=x.2 i:=by
  let m:=Streaming.sym false (Fields.bits x);have prev (j:ℕ) (ne:j≠x.1):ram x j=m j:=other_write m _ j ne
  have raw (j:ℕ):m j=TrackLoad.valbit x j:=(TrackLoad.list_value x j).symm
  refine ⟨(last_write m _).trans (read_constant ..),?_,?_⟩
  · rw [prev _ (by omega),raw];exact dif_neg (fun h=>by have hx:x.1+1<x.1:=h.2;omega)
  · intro i;rw [prev _ (Nat.ne_of_lt i.isLt),raw]
    change (if h:0≤((i.val:ℕ):ℤ) ∧ ((i.val:ℕ):ℤ).toNat<x.1 then x.2 ⟨_,h.2⟩ else false)=_
    rw [dif_pos ⟨Int.ofNat_zero_le _,i.isLt⟩];rfl
theorem word_cell (xs:List Bool) (i:ℕ) (b:Bool) (h:xs[i]?=some b):ram (Fields.word xs) i=b:=by
  obtain ⟨hi,eq⟩:=List.getElem?_eq_some_iff.mp h
  exact ((cells (Fields.word xs)).2.2 ⟨i,hi⟩).trans eq
#print axioms read
#print axioms word_cell
end Paper7.GlobalParityBareSigns

