import Paper7.AlgebraPermissionExposedBatchSource
import Paper7.PermissionBareHeaderFile

/-! The complete self-delimiting batch is printed by a single ordinary
transducer from the original signed CNF. The only size available before
parsing is the actual source length. -/
namespace Paper7.PermissionExposedBatchFile
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedQueryWire PermissionExposedPairStream
  PermissionExposedBatchSource NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def length_:Term 1:=.var 0
def addr:Term 2:=(startT length_).up.plus ((Term.constant 2).times (.var (Fin.last 1)))
def ports:FamilyFile.Selection 1:=⟨countT length_,addr,addr.plus (.constant 1)⟩
def keep:Term 1:=(capT length_).plus (.constant 1)
def family:Family 1:=PermissionBareHeader.program (PermissionExposedBatchSource.program PermissionExposedSourceFlags.L) length_ keep
def result (x:Input):=Fields.word (FamilyFile.original family ports x)

theorem addresses (v:Fin 1→ℕ):ports.pairs v=sites (base (v 0)) (PermissionExposedBatchWire.count (v 0)):=by
  unfold ports FamilyFile.Selection.pairs sites
  rw [count_eval]
  apply List.map_congr_left;intro j _
  have h:addr.eval (extend v j)=base (v 0)+2*j:=by
    simp only [addr,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,extend,Fin.lastCases_last,start_eval];rfl
  change (addr.eval (extend v j),addr.eval (extend v j)+1)=_;rw [h]

theorem bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (charged:n≤(write F).length):
    Fields.bits (result (Fields.word (write F)))=(PermissionExposedBatchWire.files F (total F)).flatMap word:=by
  let L:=(write F).length;let u:Fin 1→ℕ:=fun _=>L
  let v:=PermissionBareHeader.dims F;let s:=slots F L;let raw_:=memory (write F)
  let bare:=rows 0 raw_ (family.rows u)
  let prev:=rows 0 raw_ ((PermissionExposedBatchSource.program PermissionExposedSourceFlags.L).rows v)
  obtain ⟨bw,rows_⟩:=PermissionBareHeader.limits F
  have dims:∀i,v i≤L:=by intro i;fin_cases i;exact bw.le;exact rows_;exact le_rfl;exact charged
  have reached:=PermissionExposedBatchSource.computed F three PermissionExposedSourceFlags.L v ⟨rfl,rfl,rfl,rfl⟩ dims
  obtain ⟨l,window,bits⟩:=reached
  change s.length=PermissionExposedBatchWire.count L at l
  change view prev (base L) (raw s).length=raw s at window
  have endpoint:keep.eval u=base L+PermissionExposedBatchWire.extent L+1:=by
    change (capT length_).eval u+1=_;rw [cap_eval];rfl
  have region:(raw s).length=PermissionExposedBatchWire.extent L:=by
    rw [raw_length,l,PermissionExposedBatchWire.twice]
  have source:=PermissionBareHeader.from_bytes F (PermissionExposedBatchSource.program PermissionExposedSourceFlags.L)
    length_ keep u rfl charged rows_
  have same:view bare (base L) (raw s).length=view prev (base L) (raw s).length:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext j
    exact source _ (by rw [endpoint];have:=j.isLt;omega)
  have parsed:=PermissionExposedPairStream.printed bare (base L) s (same.trans window)
  rw [l] at parsed
  rw [result,Fields.bits_word,FamilyFile.original,Fields.bits_word,FamilyFile.result,addresses]
  exact parsed.trans bits

private theorem package (P:Family 1) (s:FamilyFile.Selection 1) (Q:(Input→Input)→Prop)
    (ok:Q (fun x=>Fields.word (FamilyFile.original P s x))):
    ∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D out f (fun l=>C*(l+1)^e) ∧ Q f:=by
  obtain ⟨C,e,exec⟩:=FamilyFile.files P s
  exact ⟨FamilyFile.transducer P s,FamilyFile.output P s,_,C,e,exec,ok⟩

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    PrintsWithin D out f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀c∈F,c.length≤3)→n≤(write F).length →
      Fields.bits (f (Fields.word (write F)))=(PermissionExposedBatchWire.files F (total F)).flatMap word:=by
  let Q: (Input→Input)→Prop:=fun f=>∀(n:ℕ) (F:CNF (Fin n)),(∀c∈F,c.length≤3)→n≤(write F).length →
      Fields.bits (f (Fields.word (write F)))=(PermissionExposedBatchWire.files F (total F)).flatMap word
  exact package family ports Q (fun _ F t q=>bytes F t q)

#print axioms ordinary
end Paper7.PermissionExposedBatchFile
