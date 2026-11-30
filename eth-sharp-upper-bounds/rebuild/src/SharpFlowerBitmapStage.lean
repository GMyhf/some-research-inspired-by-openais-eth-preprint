import SharpFlowerBitmapLane

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)

structure BitmapStage (k : ℕ) where
  lane : BitmapLane k
  writtenBits : Word

namespace BitmapStage
variable {k : ℕ}
def cap (x : BitmapStage k) : ℕ := (x.lane.code.slots+1)^k
def retained (x : BitmapStage k) : Word := pair (tally x.cap)
  (pair (tally x.lane.code.slots) (records x.lane.rows))
def state (x : BitmapStage k) : Word := pair (tally x.lane.code.code) (pair x.retained x.writtenBits)
def input (x : BitmapStage k) : Word := false::x.state
def output (x : BitmapStage k) : Word :=
  decide (x.cap≤x.lane.code.code+1)::pair (tally (x.lane.code.code+1))
    (pair x.retained (x.writtenBits++x.lane.output))

theorem prep (k : ℕ) :
    Prints (input (k:=k)) (fun x=>x.lane.input) := by
  have raw : Prints (input (k:=k)) (state (k:=k)) := dropOne _ _
  have keep : Prints input (retained (k:=k)) := raw.second.first
  exact (raw.first.both keep.second.first).both keep.second.second

theorem after_ (k : ℕ) :
    Prints (fun x : BitmapStage k=>pair x.lane.output x.input) output := by
  let s := fun x : BitmapStage k=>pair x.lane.output x.input
  have b : Prints s (fun x=>x.lane.output) := fst_ _ _
  have raw : Prints s state := (snd_ _ _).then_ (dropOne _ _)
  have rank := raw.first.successor
  have keep : Prints s (retained (k:=k)) := raw.second.first
  have more : Prints s (fun x=>[decide (x.lane.code.code+1<x.cap)]) := by
    apply ((rank.both keep.first).then_ (lessThan _ _)).congr
    intro x
    simp [tally]
  have flag : Prints s (fun x=>[decide (x.cap≤x.lane.code.code+1)]) := by
    apply (choose more (constant s [false]) (constant s [true])).congr
    intro x
    by_cases b:x.lane.code.code+1<x.cap
    · simp [b,Nat.not_le_of_lt b]
    · simp [b,Nat.le_of_not_gt b]
  exact flag.append (rank.both (keep.both (raw.second.second.append b)))

/-- Actual position step: computes a measured arbitrary membership lane,
increments the stored rank, and appends exactly one output bit during
the same ordinary run. -/
theorem actual_bitmap_step (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : BitmapStage k→ℕ,
      ∀ x : BitmapStage k, ∃ t≤T x,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t (W x) := by
  obtain ⟨D,d,C,c,A,a,K,e,g⟩ := BitmapLane.actual_lane k
  obtain ⟨Z,o,B,b,r⟩ := callback (prep k) (after_ k) D d
  let overhead (x : BitmapStage k) := B*(x.input.length+x.lane.output.length+1)^b
  let G (x : BitmapStage k) := C*(x.lane.input.length+(x.lane.query.live x.lane.rows.length).length+1)^c
  let F (x : BitmapStage k) := K*((x.lane.query.live 0).length+(x.lane.query.live x.lane.rows.length).length+1)^e
  let fees (x : BitmapStage k) (i : ℕ) := A*((false::x.lane.query.live i).length+1)^a
  refine ⟨Z,o,fun x=>overhead x+G x+F x+spent x.lane.query.live (fees x) x.lane.rows.length,
    fun x=>overhead x+(G x+max (F x) (spaceAt x.lane.query.live (fees x) x.lane.rows.length)),?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := g x.lane
  obtain ⟨u,hu,ans⟩ := r x t _ ret
  refine ⟨u,?_,ans⟩
  change t≤G x+F x+spent x.lane.query.live (fees x) x.lane.rows.length at ht
  change u≤overhead x+t at hu
  change u≤overhead x+G x+F x+spent x.lane.query.live (fees x) x.lane.rows.length
  omega
end BitmapStage
#print axioms BitmapStage.actual_bitmap_step
end ETHSharpOuter.SparseDfs.Flower

