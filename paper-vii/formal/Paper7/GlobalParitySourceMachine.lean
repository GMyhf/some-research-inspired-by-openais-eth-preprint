import Paper7.GlobalParitySourceMatrix
import Paper7.PermissionRightDeclaredFile

/-! Measure the occurrence count and produce the complete adjacency file on
one ordinary machine starting at the compact signed input. -/
namespace Paper7.GlobalParitySourceMachine
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat NativeBinary
open PermissionExposedReplySlice GlobalParitySourceMatrix
def a:=PermissionExposedSourceLocation.original
def width_:Term 5:=count a.up.vars a.up.rows_ index
def body:Family 5:=.seq (GlobalParitySourceMatrix.program a.up index) (PermissionExposedAnswerPrefix.program a.up.end_ width_)
def program:Family 4:=.seq PermissionExposedRankRun.program (PermissionExposedOccurrenceCounter.select_ a.ptr a.rows_ a.bytes_ body)
theorem original (F:CNF (Fin n)) (three:∀C∈F,C.length≤3):
    let v:=PermissionBareHeader.dims F;let out:=rows 0 (memory (PermissionIndexedFile.write F)) (program.rows v)
    Head out 0 (bytes F).length ∧ view out ((bytes F).length+1) (bytes F).length=bytes F:=by
  let v:=PermissionBareHeader.dims F;let input:=memory (PermissionIndexedFile.write F)
  let r:=Fintype.card (Position F);let w:=extend v r
  let raw:=rows 0 input (PermissionExposedRankRun.program.rows v);let mid:=rows 0 raw ((GlobalParitySourceMatrix.program a.up index).rows w)
  have picked:=PermissionExposedOccurrenceCounter.picked F a.ptr a.rows_ a.bytes_ body v rfl rfl rfl
  have pre:=from_file F three v ⟨rfl,rfl,rfl,rfl⟩;have pre5:Ready F a.up w raw:=lift pre r
  have mass:index.eval w=total F:=(index_value ..).trans (measured F)
  obtain ⟨len,buf⟩:=emitted F three a.up index w raw pre5 mass
  change width_.eval w=(bytes F).length at len
  obtain ⟨head,restore⟩:=PermissionExposedAnswerPrefix.computed a.up.end_ width_ w mid
  change Head (rows 0 input (_++_)) _ _ ∧ view (rows 0 input (_++_)) _ _=_
  rw [rows_append,picked];change Head (rows 0 raw (_++_)) _ _ ∧ view (rows 0 raw (_++_)) _ _=_
  rw [rows_append,←len];exact ⟨head,restore.trans buf⟩

def cap (L:Term d):=let s:=((Term.constant 5).times L).plus (.constant 3)
  ((Term.constant 2).times (s.times s)).plus (.constant 1)
theorem room (F:CNF (Fin n)) (small:n≤(PermissionIndexedFile.write F).length):
    let L:=(PermissionIndexedFile.write F).length
    2*(bytes F).length+1≤2*((5*L+3)*(5*L+3))+1:=by
  let L:=(PermissionIndexedFile.write F).length
  have row:F.length≤L:=(PermissionBareHeader.limits F).2;let h:=total F
  have src:L=3*PermissionIndexedFile.width n F.length+1+F.length+h*(PermissionIndexedFile.width n F.length+2):=PermissionIndexedFile.length F
  have hlim:h≤L:=by have z:=Nat.le_mul_of_pos_right h (by omega:0<PermissionIndexedFile.width n F.length+2);omega
  have v:dim F≤5*L+3:=by change n+F.length+3+h*3≤5*L+3;omega
  dsimp only [bytes];rw [List.length_ofFn];gcongr

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Relativized Counter
open PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
noncomputable section
theorem charged:Computed explicitSource (fun I=>Fields.word (bytes I.f)):=by
  obtain ⟨D,o,f,C,e,all_,run_⟩:=NativePhysicalSlots.dynamic_file program (by decide:4≤252)
  apply from_total _ _ D o f C e all_ ?_;intro I
  obtain ⟨head,data⟩:=original I.f I.arity
  have word:Fields.bits (f I.explicitSource)=bytes I.f:=(run_ _ _ _ head).trans data
  rw [←Fields.word_bits (f I.explicitSource),word]
theorem bare:Computed (fun I:{J:Instance//J.Bounded}=>I.val.source) (fun I=>Fields.word (bytes I.val.f)):=by
  let L:=PermissionBareHeader.lengthTerm
  obtain ⟨D,o,f,C,e,all_,read⟩:=PermissionBareHeader.binary_file program L (cap L)
  have found (J:{I:Instance//I.Bounded}):∃tail,Fields.bits (f J.val.source)=Tagged.pairWord (bytes J.val.f) tail:=by
    let I:=J.val;let v:Fin 1→ℕ:=fun _=>(PermissionIndexedFile.write I.f).length
    have bounded:I.vars≤(PermissionIndexedFile.write I.f).length:=J.property
    have got:=read I.vars I.f bounded (PermissionBareHeader.limits I.f).2
    obtain ⟨head,data⟩:=original I.f I.arity
    have space:(cap L).eval v=2*((5*(PermissionIndexedFile.write I.f).length+3)*(5*(PermissionIndexedFile.write I.f).length+3))+1:=by
      simp only [cap,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
    obtain ⟨tail,h⟩:=PermissionRightDeclaredWindow.capture _ (bytes I.f) ((cap L).eval v) head data (space.symm ▸ room I.f bounded)
    exact ⟨tail,got.trans h⟩
  choose tail eq using found
  apply compose _ (projection (fun J:{I:Instance//I.Bounded}=>bytes J.val.f) tail);apply from_total _ _ D o f C e all_ ?_
  intro J;rw [←Fields.word_bits (f J.val.source),eq]
#print axioms original
#print axioms bare
end
end Paper7.GlobalParitySourceMachine
