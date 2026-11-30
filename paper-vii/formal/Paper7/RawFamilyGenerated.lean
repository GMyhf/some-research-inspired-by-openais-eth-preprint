import Paper7.RawFamilyCapture
import Paper7.WordMultiTapeTemplateRecords
import Paper7.WordMultiTapeCounterStreamRows

/-! The actual measured dimensions feed an arbitrary fixed row family.
The full row file is generated once after the last original token. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open Call Interpreter RecordSource Fold.FinalCall
open DNNF.OrdinaryTree.SparseOrder.SourceTape DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource

def firstScan (F : Family k):=Fold.FinalCall.first (capture (k:=k)) F.recordPrinter.scratch
def secondScan (F : Family k):=Fold.FinalCall.second (fun _ : Token k=>.skip) F.recordPrinter (parent 48)
def registerCount (F : Family k):=width (k+48+1) F.recordPrinter.scratch
def resultRows (F : Family k) (v : Fin k→ℕ) (xs : List Bool):=Raw.seeds 0 xs++F.rows v
def generationFee (F : Family k):Fee:=
  .add (.add (.mul .input (.add (.mul (.fixed 10) .input) (.fixed 26))) (.fixed 2)) F.recordPrinter.fee

theorem skip_pass (xs : List X) (s : Store Z k):Fold.Pass (fun _ : X=>.skip) s xs (2*xs.length) s:=by
  induction xs with
  | nil=>simpa using Fold.Pass.nil (code:=fun _ : X=>.skip) s
  | cons x xs ih=>simpa only [List.length_cons,show 1+1+2*xs.length=2*(xs.length+1) from by omega] using Fold.Pass.cons (Does.skip s) ih

theorem generated (F : Family k) (v : Fin k→ℕ) (xs : List Bool):
    ∃p q : ℕ,∃middle last : Store Sym (registerCount F),
      p+q≤(generationFee F).eval (file v xs).length ∧
      Fold.Pass (firstScan F) (Fold.Replay.zero Sym (registerCount F)) (file v xs) p middle ∧
      Fold.Pass (secondScan F) middle (file v xs) q last ∧
      last.out=Compare.file (resultRows F v xs):=by
  let L:=(file v xs).length
  let P:=F.recordPrinter
  obtain ⟨u,mid,hu,scan,params,bytes⟩:=captured v xs
  have one:=count_pass scan P.scratch 0
  change Fold.Pass _ (state (fun _ : Fin (k+48+1)=>0) P.scratch 0 []) _ _ _ at one
  rw [zero_bank,Nat.zero_add] at one
  have whole:∀i,mid.reg (parent 48 i)≤L:=by
    intro i
    change (mid.reg ∘ parent 48) i≤L
    rw [params]
    exact (input_bounds v xs).1 i
  obtain ⟨q,hq,two⟩:=terminal_pass (skip_pass (file v xs) mid) P (parent 48)
    mid.out (input_bounds v xs).2.2 whole
  rw [params,bytes] at two
  have text_:Compare.file (Raw.seeds 0 xs)++P.text v=Compare.file (resultRows F v xs):=by
    rw [show P=F.recordPrinter from rfl,F.record_file,resultRows,Compare.add_file]
    rfl
  rw [text_] at two
  rw [bytes] at one
  have source:(header v k le_rfl).length+xs.length+1=L:=by simp [L,file,Nat.add_assoc]
  have payloadSmall:xs.length≤L:=(input_bounds v xs).2.1
  have payloadPrice:xs.length*(10*xs.length+18)≤L*(10*L+18):=
    Nat.mul_le_mul payloadSmall (by omega)
  refine ⟨_,q,_,_,?_,one,two,rfl⟩
  change q≤2*L+3*L+P.fee.eval L at hq
  dsimp only [P] at hq
  change u+L+q≤(generationFee F).eval L
  simp only [generationFee,Fee.eval]
  have split_:L*(10*L+26)=L*(10*L+18)+8*L:=by ring
  rw [split_]
  omega

#print axioms generated
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
