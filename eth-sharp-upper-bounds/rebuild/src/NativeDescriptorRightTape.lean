import NativeBucketAllIncidence
import TrackGather

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBucket.Width.Endpoint (point actual_incidence_tape)
open SharpETH.Compact.ActualTrack (gather gathered)

def rightGroupOrdered (a : NativeBucket.Job) : List (Nat × Fin a.q.n) :=
  (List.finRange a.J).flatMap (fun g=>({a with g:=g.val} : NativeBucket.Job).ordered)

def rightGroupRaw (a : NativeBucket.Job) := pair (pair (tally a.J) (tally a.h)) a.q.input

def rightGroupFrame (a : NativeBucket.Job) (g : Nat) :=
  ({a with g:=g} : NativeBucket.Job).ordered.flatMap
    (fun e=>pair (point e.1 e.2.val) [])

theorem right_per_bucket :
    Computes (fun s : NativeBucket.Job × Nat=>pair (rightGroupRaw s.1) (tally s.2))
      (fun s=>rightGroupFrame s.1 s.2) := by
  let raw := fun s : NativeBucket.Job × Nat=>pair (rightGroupRaw s.1) (tally s.2)
  let r := copy raw
  let u := fun s : NativeBucket.Job × Nat=>({s.1 with g:=s.2} : NativeBucket.Job)
  have prep : Prints raw (NativeBucket.Job.raw ∘ u) :=
    (r.first.first.first.both (r.second.both r.first.first.second)).both r.first.second
  exact prep.computes.then_ (actual_incidence_tape.reindex u)

theorem right_group_tape :
    Computes rightGroupRaw (fun a=>(rightGroupOrdered a).flatMap (fun e=>pair (point e.1 e.2.val) [])) := by
  have run := gather rightGroupRaw (fun a=>a.J-1) rightGroupFrame right_per_bucket
  let p := copy rightGroupRaw
  let t := p.first.first
  have len : Prints rightGroupRaw (fun a=>tally (a.J-1)) := by
    apply ((t.both (constant rightGroupRaw [true])).then_
      (difference (fun a : NativeBucket.Job=>tally a.J) (fun _=>[true]))).congr
    intro a
    simp [tally]
  apply ((len.both p).computes.then_ run).congr
  intro a
  unfold gathered rightGroupOrdered rightGroupFrame
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr a.pos),← List.map_coe_finRange,List.flatMap_map,
    List.flatMap_assoc]
  rfl

#print axioms right_per_bucket
#print axioms right_group_tape
end SharpETH.Compact.NativeDescriptorMonomials
