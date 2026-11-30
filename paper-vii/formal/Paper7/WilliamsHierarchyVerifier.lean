import Paper7.WilliamsHierarchyPackedCheck
import Paper7.CircuitLanguageWitnessSlice

/-! Convert the interpreter's actual singleton answer tape into the
ordinary verifier's accepting register, including on arbitrary input. -/
noncomputable section
namespace Paper7.WilliamsHierarchy.Verifier
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Files
def instruction (v:Query 2 1 2→Bool):Option (Action 2 1 2):=
  if v (.inl 0) then none else some ⟨![true,v (.inr (0,0))],fun i h=>v (.inr (i,h)),fun _=>1⟩
def kernel:Machine 2 1 2:=⟨Vector.ofFn (fun i=>instruction (decodeKey i))⟩
abbrev reader:Decider:=⟨2,1,kernel,fun _=>false,1⟩
theorem fetched (C:Config 2 1 2):kernel.table[code (read C)]=instruction (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]
theorem readout (w:Word):let C:=run reader.machine (reader.initial (Fields.word w)) 1
    reader.stopped C ∧ C.register reader.accept=w.headD false:=by
  let s:Config 2 1 2:=reader.initial (Fields.word w)
  have hit:WordSimulation.MultiTape.read s (.inr (0,0))=w.headD false:=by
    change (reader.initial (Fields.word w)).tape 0 0 0=_;rw [source_cells];change Relativized.RawWriter.sourceCell (Fields.word w) 0 0=_
    have h:=WitnessSlice.cell w 0;cases w <;>exact h
  have row:instruction (read s)=some (⟨![true,w.headD false],fun i h=>s.tape i (s.head i) h,fun _=>1⟩:Action 2 1 2):=by
    rw [instruction,show WordSimulation.MultiTape.read s (.inl 0)=false from rfl,hit];rfl
  have regs:(step kernel s).register=![true,w.headD false]:=by
    rw [step,result,fetched s,row,Option.getD_some];rfl
  have stop:reader.stopped (step kernel s):=by
    change kernel.table[_]=none;rw [fetched];unfold instruction
    have done_:WordSimulation.MultiTape.read (step kernel s) (.inl 0)=true:=congrFun regs 0
    rw [done_,if_pos rfl]
  exact ⟨stop,congrFun regs 1⟩
theorem actual:∃V:Decider,∃A d:ℕ,∃value:Word→Bool,
    (∀w:Word,∃t≤A*(w.length+1)^d,let C:=run V.machine (V.initial (Fields.word w)) t
      V.stopped C ∧ C.register V.accept=value w) ∧ (∀u:Check,value u.disk=u.answer):=by
  obtain ⟨D,o,F,B,e,clock,legal⟩:=Check.printed
  let value:=fun w:Word=>(Fields.bits (F (Fields.word w))).headD false
  refine ⟨call D o reader,B+2,e,value,?_,?_⟩
  · intro w;obtain ⟨t,ht,stop,head,cells⟩:=clock (Fields.word w)
    let y:=Fields.bits (F (Fields.word w))
    have file:Fields.word y=F (Fields.word w):=Fields.word_bits _
    have good (i:ℤ) (b:Fin 2):(run D.machine (D.initial (Fields.word w)) t).tape o i b=Relativized.RawWriter.sourceCell (Fields.word y) i b:=file ▸ cells i b
    obtain ⟨u,hu,last_,v⟩:=called D o reader (Fields.word w) y t 1 stop head good (readout y).1
    have hpow:1≤(w.length+1)^e:=Nat.one_le_pow _ _ (Nat.succ_pos _)
    change t≤B*(w.length+1)^e at ht
    exact ⟨u,hu.trans (by nlinarith only [ht,hpow]),last_,v.trans (readout y).2⟩
  · intro u;change (Fields.bits (F (Fields.word u.disk))).headD false=_;rw [legal,Fields.bits_word];rfl
end Paper7.WilliamsHierarchy.Verifier
#print axioms Paper7.WilliamsHierarchy.Verifier.actual
