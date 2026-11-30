import Paper7.AlgebraPermissionExposedDoubleSource
import Paper7.AlgebraPermissionExposedBatchFile

/-! A single ordinary binary transducer returns the entire batch of
chronological two-field requests from one bare signed original source. -/
namespace Paper7.PermissionExposedDoubleFile
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedQueryWire PermissionExposedPairStream
  PermissionExposedDoubleSource PermissionExposedDoubleWire NativeBinary WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionExposedBatchSource (base)
open PermissionExposedBatchFile (length_ addr)
open scoped Classical

def ports (n:Term 7):FamilyFile.Selection 1:=⟨countT n length_,addr,addr.plus (.constant 1)⟩
def keep (n:Term 7):Term 1:=(capT n length_).plus (.constant 1)
def family (P:Family 7) (s n:Term 7):Family 1:=
  PermissionBareHeader.program (PermissionExposedDoubleSource.program P s n PermissionExposedSourceFlags.L) length_ (keep n)
def result (P:Family 7) (s n:Term 7) (x:Input):=Fields.word (FamilyFile.original (family P s n) (ports n) x)

theorem addresses (n:Term 7) (v:Fin 1→ℕ):(ports n).pairs v=sites (base (v 0)) (count n (v 0)):=by
  unfold ports FamilyFile.Selection.pairs sites
  rw [count_eval]
  apply List.map_congr_left;intro j _
  have h:addr.eval (extend v j)=base (v 0)+2*j:=by
    simp only [addr,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,extend,Fin.lastCases_last,PermissionExposedBatchSource.start_eval];rfl
  change (addr.eval (extend v j),addr.eval (extend v j)+1)=_;rw [h]

theorem bytes {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (charged:q≤(write F).length) (P:Family 7) (s n:Term 7):
    Fields.bits (result P s n (Fields.word (write F)))=(requests F (total F) P s n).flatMap wire:=by
  let L:=(write F).length;let u:Fin 1→ℕ:=fun _=>L
  let v:=PermissionBareHeader.dims F;let ss:=slots F L P s n;let raw_:=memory (write F)
  let bare:=rows 0 raw_ ((family P s n).rows u)
  let prev:=rows 0 raw_ ((PermissionExposedDoubleSource.program P s n PermissionExposedSourceFlags.L).rows v)
  obtain ⟨bw,rows_⟩:=PermissionBareHeader.limits F
  have dims:∀i,v i≤L:=by intro i;fin_cases i;exact bw.le;exact rows_;exact le_rfl;exact charged
  obtain ⟨l,window,bits⟩:=PermissionExposedDoubleSource.computed F three P s n PermissionExposedSourceFlags.L v ⟨rfl,rfl,rfl,rfl⟩ dims
  change ss.length=count n L at l
  change view prev (base L) (raw ss).length=raw ss at window
  have endpoint:(keep n).eval u=base L+extent n L+1:=by change (capT n length_).eval u+1=_;rw [cap_eval];rfl
  have region:(raw ss).length=extent n L:=by rw [raw_length,l,twice]
  have source:=PermissionBareHeader.from_bytes F (PermissionExposedDoubleSource.program P s n PermissionExposedSourceFlags.L)
    length_ (keep n) u rfl charged rows_
  have same:view bare (base L) (raw ss).length=view prev (base L) (raw ss).length:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext j
    exact source _ (by rw [endpoint];have:=j.isLt;omega)
  have parsed:=PermissionExposedPairStream.printed bare (base L) ss (same.trans window)
  rw [l] at parsed
  rw [result,Fields.bits_word,FamilyFile.original,Fields.bits_word,FamilyFile.result,addresses]
  exact parsed.trans bits

private theorem package (P:Family 1) (s:FamilyFile.Selection 1) (Q:(Input→Input)→Prop)
    (ok:Q (fun x=>Fields.word (FamilyFile.original P s x))):
    ∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D out f (fun l=>C*(l+1)^e) ∧ Q f:=by
  obtain ⟨C,e,exec⟩:=FamilyFile.files P s
  exact ⟨FamilyFile.transducer P s,FamilyFile.output P s,_,C,e,exec,ok⟩

theorem ordinary (P:Family 7) (s n:Term 7):∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    PrintsWithin D out f (fun l=>C*(l+1)^e) ∧
    ∀(q:ℕ) (F:CNF (Fin q)),(∀c∈F,c.length≤3)→q≤(write F).length →
      Fields.bits (f (Fields.word (write F)))=(requests F (total F) P s n).flatMap wire:=by
  let Q:(Input→Input)→Prop:=fun f=>∀(q:ℕ) (F:CNF (Fin q)),(∀c∈F,c.length≤3)→q≤(write F).length →
    Fields.bits (f (Fields.word (write F)))=(requests F (total F) P s n).flatMap wire
  exact package (family P s n) (ports n) Q (fun _ F t q=>bytes F t q P s n)

#print axioms ordinary
end Paper7.PermissionExposedDoubleFile
