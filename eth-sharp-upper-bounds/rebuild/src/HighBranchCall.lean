import HighBranchRequest
import NativeSharpAdapter
import SharpSparseAccumulator

namespace SharpETH.HighLaunch
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs
open Paper7.NativeDfsLeaf.MaskFile (mask)
set_option warningAsError true
set_option autoImplicit false

private theorem code_eq (w x : ℕ) : lowBits w x = mask w x := by
  rw [lowBits_matches_native,mask,Paper7.NativeBinary.low_digits]

/-- Narrow actual file-call boundary. One prepared request and one current
n+1-bit count; the other lane supplies only the mode-kernel file run. -/
structure BranchCall where
  q : Query
  h : q.H → Bool
  old : ℕ

def BranchCall.request (a : BranchCall) := a.q.request a.h
def BranchCall.word (a : BranchCall) := lowBits (a.q.n+1) a.old
noncomputable def BranchCall.answer (a : BranchCall) := lowBits (a.q.n+1) (a.q.liveCount a.h)
def BranchCall.input (a : BranchCall) := pair a.request a.word
noncomputable def BranchCall.output (a : BranchCall) :=
  lowBits (a.q.n+1) ((a.old+a.q.liveCount a.h)%2^(a.q.n+1))

noncomputable def BranchCall.addition (a : BranchCall) : Addition :=
  ⟨a.q.n+1,a.old,a.q.liveCount a.h⟩

theorem physical_commit :
    Prints (fun a : BranchCall=>pair a.answer a.input) BranchCall.output := by
  let p := copy (fun a : BranchCall=>pair a.answer a.input)
  have w : Prints (fun a : BranchCall=>pair a.answer a.input)
      (fun a=>a.addition.input) := by
    apply (p.second.second.both p.first).congr
    intro a
    simp only [BranchCall.word,BranchCall.answer,BranchCall.addition,Addition.input,code_eq]
  apply (w.then_ (modular_add.reindex BranchCall.addition)).congr
  intro a
  exact (code_eq _ _).symm

theorem actual_call_add (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ C e : ℕ, ∀ (a : BranchCall) (t W : ℕ),
      FileCall.Returns D o (Fields.word a.request) (Fields.word a.answer) t W →
      let P := C*(a.input.length+a.answer.length+1)^e
      ∃ u ≤ P+t, FileCall.Returns Z z (Fields.word a.input) (Fields.word a.output) u (P+W) :=
  callback (fst_ BranchCall.request BranchCall.word) physical_commit D o

#print axioms physical_commit
#print axioms actual_call_add
end SharpETH.HighLaunch
