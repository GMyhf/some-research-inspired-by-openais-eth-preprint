import SharpFlowerQueueSelector
import SharpSparseLinkedWalk

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Matching retained header and genuine stack continuation. There is no
terminal-history field in this native streaming input. -/
structure StreamFork (k : ℕ) where
  raw : WinnerRaw k
  rest : Word
  total : Word

namespace StreamFork
variable {k : ℕ}
def input (x : StreamFork k) : Word := pair x.raw.input (pair x.rest x.total)
def event (x : StreamFork k) : BranchEvent :=
  let p:=x.raw.childExport
  ⟨childFrame p.fuel p.a.vector,childFrame p.fuel p.b.vector,p.header,x.rest,x.total⟩
def output (x : StreamFork k) : Word := ETHSharpOuter.SparseDfs.Event.wire (.inl x.event)

/-- A true winner generates and serializes both proper-fuel bitmap
frames, preserving only the old count word and pending stack; no
historical leaf bitmaps are materialized. Emits the exact event wire. -/
theorem actual_fork (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c : ℕ, ∃ T W : WinnerRaw k→ℕ,
      ∀ x : StreamFork k,
        let P := C*(x.input.length+x.raw.childExport.output.length+1)^c
        ∃ t≤P+T x.raw, FileCall.Returns Z o (Fields.word x.input)
          (Fields.word x.output) t (P+W x.raw) := by
  obtain ⟨D,d,T,W,go⟩ := WinnerRaw.actual_bitmap_children k
  let s := fun x : StreamFork k=>pair x.raw.childExport.output x.input
  have r : Prints s (fun x=>x.raw.childExport.output) := fst_ _ _
  have p : Prints s input := snd_ _ _
  have post : Prints s output :=
    ((r.second.first.both (r.second.second.both (r.first.both p.second))).tag false)
  obtain ⟨Z,o,C,c,step_⟩ := callback (fst_ (fun x : StreamFork k=>x.raw.input)
    (fun x=>pair x.rest x.total)) post D d
  refine ⟨Z,o,C,c,T,W,?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := go x.raw
  obtain ⟨v,hv,out⟩ := step_ x u _ ret
  exact ⟨v,by
    change v≤C*(x.input.length+x.raw.childExport.output.length+1)^c+u at hv
    omega,out⟩
end StreamFork

#print axioms StreamFork.actual_fork
end ETHSharpOuter.SparseDfs.Flower


