import ClauseTermStep

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeHighTerm (mask)
open SharpUpper.Canonical (signed)

structure CodedTerm where
  n : Nat
  code : Nat
  valid : code/2<n
  prior : Finset (Fin n)

def CodedTerm.inner (s : CodedTerm) : TermStep :=
  ⟨⟨s.n,⟨s.code/2,s.valid⟩⟩,decide (s.code%2=1),s.prior⟩
def CodedTerm.src (s : CodedTerm) := pair (tally s.n) (pair (signed s.code) (mask s.prior))

theorem canonical_literal_term :
    Computes CodedTerm.src (fun s=>s.inner.out) := by
  have raw := copy CodedTerm.src
  have n := raw.first
  have fields : Prints CodedTerm.src
    (fun s=>pair (pair (tally (s.code/2)) [decide (s.code%2=1)]) (mask s.prior)) := raw.second
  have job : Prints CodedTerm.src (fun s=>s.inner.input) :=
    (n.both fields.first.first).both (fields.first.second.both fields.second)
  exact job.computes.then_ (actual_literal_term.reindex CodedTerm.inner)

#print axioms canonical_literal_term
end SharpETH.GeneralSender.ClauseBank
