import SharpFlowerCurrentEgress

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure QueueCodec (k : ℕ) where
  vars : ℕ
  M : ℕ
  fuel : ℕ
  bitmap : Word
  exact : bitmap.length=(2*vars+1)^k
  pending : ℕ
  rest : Word
  done_ : Word

namespace QueueCodec
variable {k : ℕ}

def tail_ (x : QueueCodec k) : Word := pair (tally (x.pending+1)) (pair x.rest x.done_)
def current (x : QueueCodec k) : CurrentCodec k :=
  ⟨x.vars,x.M,x.fuel,x.bitmap,x.exact,x.tail_⟩
def source (x : QueueCodec k) : Word :=
  pair x.current.header (pair (tally (x.pending+1)) (pair (pair x.current.frame x.rest) x.done_))

/-- Copy the actual first pending frame out of the source queue layout.
The counter, rest of pending stack, and completed suffix all come from
the physical source. We expose them as an opaque retained continuation. -/
theorem extract (k : ℕ) :
    Prints (source (k:=k)) (fun x=>x.current.input) := by
  let s := source (k:=k)
  have hdr : Prints s (fun x=>x.current.header) := fst_ _ _
  have raw : Prints s (fun x=>pair (tally (x.pending+1)) (pair (pair x.current.frame x.rest) x.done_)) :=
    snd_ _ _
  have item := raw.second.first.first
  have tail_ := raw.first.both (raw.second.first.second.both raw.second.second)
  exact hdr.both (item.both tail_)

theorem actual_current (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : QueueCodec k→ℕ, ∀ x : QueueCodec k,
      ∃ u≤T x, FileCall.Returns Z o (Fields.word x.source)
        (Fields.word x.current.prepared) u (W x) := by
  obtain ⟨D,A,a,B,b,J,j,t,w,_,go⟩ := CurrentCodec.actual_ingress k
  obtain ⟨Z,o,C,c,run_⟩ := forward (extract k) D.device D.out
  let P (x : QueueCodec k) := C*(x.source.length+1)^c
  let Q (x : QueueCodec k) := A*(x.current.input.length+1)^a
  let R (x : QueueCodec k) := B*(x.current.input.length+1)^b
  refine ⟨Z,o,fun x=>P x+1+Q x+1+R x+t x.current,
    fun x=>max (P x) (max (Q x) (R x+w x.current)),?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := go x.current
  obtain ⟨v,hv,done_⟩ := run_ x (Fields.word x.current.prepared) u _ ret
  refine ⟨v,?_,done_⟩
  change u≤Q x+1+R x+t x.current at hu
  change v≤P x+1+u at hv
  change v≤P x+1+Q x+1+R x+t x.current
  omega

/-- Exact original false decision packet for fuel-zero slices. Distinct
from the generic prepared-state marker passed to later compact stages. -/
theorem zero_packet (k : ℕ) :
    Prints (fun x : {x : QueueCodec k // x.fuel=0}=>x.1.source)
      (fun _=>pair [false] []) :=
  constant _ _

end QueueCodec
#print axioms QueueCodec.actual_current
end ETHSharpOuter.SparseDfs.Flower
