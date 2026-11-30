import NativeSupportParity
import NativeHighRow

namespace SharpETH.Compact.NativeHighNormalized
open Paper7 NativeDfsControl.Files
open NativeHighTerm (mask)

def prepared (a : NativeHighRow.Job) : NativeSupportNormalize.Job :=
  ⟨a.n,restrictTerms a.ts a.T a.F⟩

def output (a : NativeHighRow.Job) :=
  NativeSupportNormalize.records
    (NativeSupportParity.stable (prepared a).ts [] (prepared a).ts)

theorem computes_restrict_normalize : Computes NativeHighRow.Job.src output := by
  let p := copy NativeHighRow.Job.src
  have n : Prints NativeHighRow.Job.src (fun a=>tally a.n) :=
    p.first.length_.congr (fun a=>by simp [mask])
  have inputs : Computes NativeHighRow.Job.src (fun a=>(prepared a).input) :=
    n.computes.both NativeHighRow.computes_restricted_row
  exact inputs.then_ (NativeSupportParity.actual_stable.reindex prepared)

theorem original_parity (a : NativeHighRow.Job) (A : Finset (Fin a.n))
    (good : Disjoint a.T a.F) (live : Disjoint A a.F) :
    HighSubstitute.residue (NativeSupportParity.stable (prepared a).ts [] (prepared a).ts) A =
      HighSubstitute.residue a.ts (A∪a.T) := by
  rw [NativeSupportParity.stable_parity,HighSubstitute.residue_eq,HighSubstitute.residue_eq]
  rw [show (prepared a).ts=restrictTerms a.ts a.T a.F from rfl,
    restrictTerms_count a.ts a.T a.F A good live]

#print axioms computes_restrict_normalize
#print axioms original_parity
end SharpETH.Compact.NativeHighNormalized
