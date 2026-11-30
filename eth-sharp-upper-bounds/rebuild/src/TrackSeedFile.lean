import TrackSeedTerm
import TrackGather
import TrackSum
import TrackCoeffStage
import Paper7.NativeDfsFileSplit

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary PermissionCoordinateInput
open NativeDfsControl.Files

structure SeedJob where
  p : Nat
  d : Nat
  k : Nat

def SeedJob.file (s : SeedJob) : W := pair (tally s.p) (pair (tally s.d) (tally s.k))
def SeedJob.termAt (s : SeedJob) (i : Nat) : Coeff s.p :=
  (SeedPoint.mk s.p s.d s.k i).term
def SeedJob.termBytes (s : SeedJob) (i : Nat) : W := encode s.p (s.termAt i)

theorem computes_seed_coeff :
    Computes SeedJob.file (fun s=>encode s.p (seed s.p s.d s.k)) := by
  have each : Computes (fun a : SeedJob × Nat => pair a.1.file (tally a.2))
      (fun a=>a.1.termBytes a.2) :=
    (prints_seed_term.reindex (fun a : SeedJob × Nat => ⟨a.1.p,a.1.d,a.1.k,a.2⟩)).computes
  have gen := gather SeedJob.file SeedJob.k SeedJob.termBytes each
  let s := copy SeedJob.file
  have collect : Computes SeedJob.file (fun a=>words a.p (a.k+1) a.termAt) :=
    ((s.second.second.both s).computes.then_ gen)
  let t := fun a : SeedJob => SumJob.mk a.p (a.k+1) a.termAt
  have req : Computes SeedJob.file (fun a=>(t a).file) :=
    s.first.computes.both (s.second.second.successor.computes.both collect)
  apply (req.then_ (prints_sum.reindex t).computes).congr
  intro a
  apply congrArg (encode a.p)
  rw [partial_sum,seed_sum]
  rfl

def seedShape (a : Nat × Nat) : W := pair (tally a.1) (tally a.2)

/-- The full packed coefficient vector of the printed polynomial modulo 2^p
comes from only the measured dimensions, not an already supplied seed vector. -/
theorem computes_seed_vector :
    Computes seedShape (fun a=>words a.1 (2*a.2+2) (seed a.1 a.2)) := by
  let raw := fun (z : (Nat × Nat) × Nat) => pair (seedShape z.1) (tally z.2)
  have step : Computes raw (fun z=>encode z.1.1 (seed z.1.1 z.1.2 z.2)) := by
    let s := copy raw
    have req : Prints raw (fun z=>(SeedJob.mk z.1.1 z.1.2 z.2).file) :=
      s.first.first.both (s.first.second.both s.second)
    exact req.computes.then_ (computes_seed_coeff.reindex (fun z : (Nat × Nat) × Nat=>⟨z.1.1,z.1.2,z.2⟩))
  let k := fun a : Nat × Nat => 2*a.2+1
  have gen := gather seedShape k (fun a i=>encode a.1 (seed a.1 a.2 i)) step
  let s := copy seedShape
  have count : Prints seedShape (fun a=>tally (k a)) :=
    (s.second.tallyTimes 2).successor
  exact ((count.both s).computes.then_ gen).congr
    (by intro a; show words a.1 (k a+1) (seed a.1 a.2) = _; rfl)

#print axioms computes_seed_coeff
#print axioms computes_seed_vector
end SharpETH.Compact.ActualTrack
