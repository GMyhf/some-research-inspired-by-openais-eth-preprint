import Paper7.DNNFOriginalPublicWholeGeometry
import Paper7.DNNFOriginalPublicProjectionProgram

/-! From one actual binary file the two input passes produce its
initialization records followed by the exact selected family program.
The final call reads only real measured head positions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Fold Emitter Interpreter
open BitStream OrdinarySource DefinitionalCNF SourceTape SourceTape.BagSource LocalScanner ClauseScan GateSource.Output
open CircuitLanguages.Preparation
set_option maxRecDepth 8192

def writerFirst (P : Printer RecordSource.Sym 6):=FinalCall.first firstCode P.scratch
def writerLast (P : Printer RecordSource.Sym 6):=FinalCall.second secondCode P readKeys
def writerCount (P : Printer RecordSource.Sym 6):=FinalCall.width fullCount P.scratch

def filePrice (P : Printer RecordSource.Sym 6) (L a av w B : ℕ):=
  firstPrice L a av w B+secondPrice L a av w+4*B+P.fee.eval (box L a w)

theorem dimensions (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (i : Fin 6):
    geometry6 (m:=m) (n:=n) s F w i≤box (inputLength s F) (addressWidth (m+n)) w:=by
  let v:=extracted s F w
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change extend v (addressWidth m) (Fin.last 5)≤_
    rw [extend,Fin.lastCases_last];exact (BitStream.width_mono (Nat.le_add_right m n)).trans (box_limits ..).2.1
  · change extend v (addressWidth m) j.castSucc≤_
    rw [extend,Fin.lastCases_castSucc];exact bounds_extracted s F w j

theorem record_join (A : Family 6) (slots : FamilyFile.Selection 6) (v : Fin 6→ℕ) (xs : List Bool):
    Compare.file (Raw.seeds 0 xs)++(FamilyFile.text A slots).text v=
      RecordSource.file (RecordSource.records (Raw.seeds 0 xs++A.rows v) (slots.pairs v)):=by
  rw [FamilyFile.file_written];simp only [Compare.file,RecordSource.file,RecordSource.records,List.flatMap_append,List.append_assoc]

theorem generated_file (A : Family 6) (slots : FamilyFile.Selection 6)
    (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (b : Bool):
    let P:=FamilyFile.text A slots;let a:=addressWidth (m+n);let av:=addressWidth m;let ys:=bitsOf s F
    let xs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys;let v:=geometry6 (m:=m) (n:=n) s F w
    ∃(h j : ℕ)(mid last : Store RecordSource.Sym (writerCount P)),h+j≤filePrice P ys.length a av w xs.length ∧
      Pass (writerFirst P) (Replay.zero _ _) xs h mid ∧ Pass (writerLast P) mid xs j last ∧
      last.out=RecordSource.file (RecordSource.records (Raw.seeds 0 xs++A.rows v) (slots.pairs v)):=by
  let P:=FamilyFile.text A slots
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let ys:=bitsOf s F
  let xs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
  let L:=ys.length
  let v:=geometry6 (m:=m) (n:=n) s F w
  let mid:=middle a av w xs ys
  let last:=terminal (m:=m) (n:=n) s F w xs
  obtain ⟨h,hc,one⟩:=first_pass m n w b ys
  obtain ⟨j,jc,two⟩:=second_pass (m:=m) (n:=n) s F w b
  have bound:∀i,last.reg (readKeys i)≤box L a w:=by
    intro i;change (last.reg ∘ readKeys) i≤_;rw [terminal_values];exact dimensions s F w i
  have nonempty:xs≠[]:=by
    intro z;have len:=congrArg List.length z
    rw [show xs.length=ProjectionHeader.charge ⟨m,n,w,b⟩+ys.length from ProjectionHeader.bits ..] at len
    simp [ProjectionHeader.charge] at len
  have first_:=FinalCall.count_pass one P.scratch 0
  change Pass (writerFirst P) (FinalCall.state (fun _ : Fin fullCount=>0) P.scratch 0 []) xs _ _ at first_
  rw [Nat.zero_add,FinalCall.zero_bank] at first_
  obtain ⟨j',cost,second_⟩:=FinalCall.terminal_pass two P readKeys mid.out nonempty bound
  have val_:last.reg ∘ readKeys=v:=terminal_values ..
  change Pass (writerLast P) _ xs j' (FinalCall.state last.reg P.scratch 0 (mid.out++P.text (last.reg ∘ readKeys))) at second_
  rw [val_] at second_
  change h≤firstPrice L a av w xs.length at hc
  change j≤secondPrice L a av w at jc
  change j'≤j+3*xs.length+P.fee.eval (box L a w) at cost
  exact ⟨_,j',_,_,by change h+xs.length+j'≤filePrice P L a av w xs.length;unfold filePrice;omega,
    first_,second_,record_join A slots v xs⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.generated_file
