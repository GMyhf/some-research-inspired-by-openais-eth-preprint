import Paper7.PermissionFixedSingleFrame
import Paper7.AlgebraPermissionExposedNativeQueries

/-! A single standard binary two-track output contains exactly the two
self-delimiting fields of the zero-subdivision native request. Its clocks
charge the whole original signed input, including all name fields. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionFixedSingleFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedSheetBudget
  PermissionExposedQueryWire PermissionExposedPairStream PermissionExposedDoubleWire PermissionFixedSingleFrame
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionExposedBatchSource (base start_eval)
open PermissionExposedBatchFile (length_ addr)
open scoped Classical
def ports (n:Term 7):FamilyFile.Selection 1:=⟨count_ n length_,addr,addr.plus (.constant 1)⟩
def keep_ (n:Term 7):Term 1:=(cap n length_).plus (.constant 1)
def family_ (P:Family 7) (s n:Term 7):Family 1:=PermissionBareHeader.program (program P s n) length_ (keep_ n)
theorem addresses (n:Term 7) (v:Fin 1→ℕ):(ports n).pairs v=sites (base (v 0)) (width_ (bytes (v 0)) (PermissionExposedHostBudget.upper n (v 0))):=by
  unfold ports FamilyFile.Selection.pairs sites
  rw [count_eval];apply List.map_congr_left;intro j _
  have h:addr.eval (extend v j)=base (v 0)+2*j:=by
    simp only [addr,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,extend,Fin.lastCases_last,start_eval];rfl
  change (addr.eval (extend v j),addr.eval (extend v j)+1)=_;rw [h]
theorem bytes_ {q:ℕ} (F:CNF (Fin q)) (three:∀c∈F,c.length≤3) (fit:q≤(write F).length) (P:Family 7) (s n:Term 7):
    FamilyFile.original (family_ P s n) (ports n) (Fields.word (write F))=wire (request_ F P s n):=by
  let L:=(write F).length;let u:Fin 1→ℕ:=fun _=>L;let v:=PermissionBareHeader.dims F
  let r:=request_ F P s n;let a:=bytes L;let b:=PermissionExposedHostBudget.upper n L;let ls:=pieces r a b
  let m:=memory (write F);let old:=rows 0 m ((program P s n).rows v);let out:=rows 0 m ((family_ P s n).rows u)
  obtain ⟨window,len,read_⟩:=computed F three P s n fit
  change view old (base L) (raw ls).length=raw ls at window
  have eq:2*width_ a b=PermissionExposedDoubleFrame.cells n L:=by
    unfold width_ PermissionExposedDoubleFrame.cells PermissionExposedQueryBatch.span;dsimp only [a,b];ring
  have sz:(raw ls).length=PermissionExposedDoubleFrame.cells n L:=by rw [raw_length,len];exact eq
  have end_:(keep_ n).eval u=base L+PermissionExposedDoubleFrame.cells n L+1:=by change (cap n length_).eval u+1=_;rw [cap_eval];rfl
  have hd:=PermissionBareHeader.from_bytes F (program P s n) length_ (keep_ n) u rfl fit (PermissionBareHeader.limits F).2
  have same:view out (base L) (raw ls).length=view old (base L) (raw ls).length:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext j
    exact hd _ (by rw [end_];have:=j.isLt;omega)
  have z:=printed out (base L) ls (same.trans window)
  rw [len] at z
  rw [FamilyFile.original,Fields.bits_word,FamilyFile.result,addresses]
  exact z.trans read_
def zero_ (h:ℕ):PermissionTransferRank.Sample h:=(0,0,0)
theorem original:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀(q:ℕ) (F:CNF (Fin q)) (sm:∀v,Fintype.card (Fiber F v)≤3) (th:∀c∈F,c.length≤3),
      q≤(write F).length→Fields.bits (f (Fields.word (write F)))=wire (PermissionExposedNativeQueries.sample_ F sm th (zero_ _)):=by
  let P:=PermissionExposedNativeHost.program;let s:=PermissionExposedNativeHost.start;let n:=PermissionExposedNativeHost.length_
  let A:=family_ P s n;let v:=ports n
  obtain ⟨C,e,run_⟩:=FamilyFile.files A v
  refine ⟨FamilyFile.transducer A v,FamilyFile.output A v,fun x=>Fields.word (FamilyFile.original A v x),C,e,run_,?_⟩
  intro q F sm th fee;rw [Fields.bits_word,bytes_ F th fee];apply congrArg wire
  apply Prod.ext
  · exact PermissionExposedNativeQueries.sheet_ F sm th (zero_ _)
  · let j:=zero_ (Fintype.card (Position F))
    dsimp only [request_,PermissionExposedNativeQueries.sample_,PermissionExposedHostData.file,Prod.snd,Prod.fst]
    apply PermissionExposedNativeHost.computed (PermissionExposedNamedIncidence.core F j) (PermissionExposedNamedIncidence.small F sm j) (PermissionExposedNamedIncidence.narrow F th j)
#print axioms original
end Paper7.PermissionFixedSingleFile
