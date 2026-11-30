import Paper7.CircuitLanguageCountSourceMeaning

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Source
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeBoolean ReductionLanguages UniformTableau

def nterm : Term 1:=.var 0
def sheet (E : Term 1):Family 1:=.seq (gateTemplate nterm nterm nterm (fun _ _=>true))
  (render (nterm.plus (.constant 1)) (chunks nterm E))
def ports (E : Term 1):FamilyFile.Selection 1:=
  ⟨size (chunks nterm E),nterm.up,(nterm.up.plus (.constant 1)).plus (.var (Fin.last 1))⟩
def incoming (E : Term 1) (x : Input):=QueryStream.binarySource (parameters x (E.eval (Fixed.values x.1))) (prefixBits x)

theorem file (E : Term 1) (x : Input):FamilyFile.original (sheet E) (ports E) x=Fields.bits (incoming E x):=by
  let n:=x.1
  let v:=Fixed.values n
  let rs:=chunks nterm E
  let cs:=allCells v rs
  let m:=memory (Fields.bits x)
  let flag:=gate n n n (fun _ _=>true)
  let ready:=writeRow 0 m flag
  let M:=rows 0 ready (install (n+1) cs)
  have rows_:(sheet E).rows v=flag::install (n+1) cs:=by
    simp only [sheet,Family.rows,gateTemplate,List.singleton_append,render_rows];rfl
  have ps:(ports E).pairs v=(List.range cs.length).map (fun i=>(n,n+1+i)):=by
    simp only [FamilyFile.Selection.pairs,ports,size_val,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last];rfl
  have below:∀c∈cs,c.index<n+1:=source_bound nterm E v
  have live:M n=true:=by
    rw [show M n=ready n from older cs (n+1) n ready (by omega)]
    simp [ready,flag,gate_value]
  have raw:∀j : Fin x.1,ready j.val=x.2 j:=by
    intro j
    have small:(j.val:ℤ)≠(n:ℤ):=by exact_mod_cast j.isLt.ne
    have val:=memory_at (Fields.bits x) ⟨j.val,by simp [Fields.bits]⟩
    simpa only [ready,flag,gate_value,if_neg small,m,Fields.bits,List.get_eq_getElem,List.getElem_ofFn] using val
  change Guarded.fields (rows 0 m ((sheet E).rows v)) 0 ((ports E).pairs v)=_
  rw [rows_,ps]
  change Guarded.fields M 0 _=_
  rw [selected M n (n+1) cs.length live,evaluated cs (n+1) ready below,reads v ready rs,input_spelling nterm E v x ready rfl raw]
  exact (encoded _).symm

theorem printed (E : Term 1):∃D : Decider,∃p : Fin D.k,∃C d : ℕ,
    PrintsWithin D p (incoming E) (fun n=>C*(n+1)^d):=by
  obtain ⟨C,d,run_⟩:=FamilyFile.files (sheet E) (ports E)
  refine ⟨FamilyFile.transducer (sheet E) (ports E),FamilyFile.output (sheet E) (ports E),C,d,?_⟩
  have eq:(fun x=>Fields.word (FamilyFile.original (sheet E) (ports E) x))=incoming E:=by
    funext x;rw [file,Fields.word_bits]
  exact eq ▸ run_

end Paper7.CircuitLanguages.Preparation.CountCompiler.Source
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Source.printed

