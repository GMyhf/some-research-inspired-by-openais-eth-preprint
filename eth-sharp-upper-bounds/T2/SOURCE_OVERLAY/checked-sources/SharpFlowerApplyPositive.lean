import SharpFlowerQueueApply
import SharpFlowerPreparedRank

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure ApplyPositive (k : ℕ) where
  raw : WinnerRaw k
  queue : QueueCodec k
  sameVars : queue.vars=raw.data.request.vars
  sameFuel : queue.fuel=raw.w.fuel

namespace ApplyPositive
variable {k : ℕ}

def child (x : ApplyPositive k) : QueueBranchApply k :=
  ⟨x.queue,x.sameFuel.symm ▸ x.raw.yes.1,x.raw.childExport.a.vector,x.raw.childExport.b.vector,
    x.raw.childExport.a.len.trans (by rw [x.sameVars]; rfl),
    x.raw.childExport.b.len.trans (by rw [x.sameVars]; rfl)⟩

def source (x : ApplyPositive k) : Word := pair x.raw.input x.queue.source

/-- Actual positive decision application: produce both proper-fuel
bitmap children from the selected source report, and apply their
untouched bitmap payloads in the same run to the live queue. -/
theorem actual (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c : ℕ, ∃ T W : WinnerRaw k→ℕ,
      ∀ x : ApplyPositive k,
        let P := C*(x.source.length+x.raw.childExport.output.length+1)^c
        ∃ t≤P+T x.raw, FileCall.Returns Z o (Fields.word x.source)
          (Fields.word x.child.output) t (P+W x.raw) := by
  obtain ⟨D,d,T,W,go⟩ := WinnerRaw.actual_bitmap_children k
  let s := fun x : ApplyPositive k=>pair x.raw.childExport.output x.source
  have ans : Prints s (fun x=>x.raw.childExport.output) := fst_ _ _
  have src : Prints s source := snd_ _ _
  have pkt := ans.then_ ((WinnerRaw.decision_printer k).reindex ApplyPositive.raw)
  have next : Prints s (fun x=>x.child.output) :=
    (pkt.both src.second).then_ ((QueueBranchApply.actual_apply k).reindex ApplyPositive.child)
  obtain ⟨Z,o,C,c,join⟩ := callback (fst_ (fun x : ApplyPositive k=>x.raw.input) (fun x=>x.queue.source)) next D d
  refine ⟨Z,o,C,c,T,W,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := go x.raw
  obtain ⟨u,hu,out⟩ := join x t (W x.raw) ret
  exact ⟨u,by
    change u≤C*(x.source.length+x.raw.childExport.output.length+1)^c+t at hu
    omega,out⟩
end ApplyPositive

#print axioms ApplyPositive.actual
end ETHSharpOuter.SparseDfs.Flower


