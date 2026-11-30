import HighParityIngress
import HighParityNormalize
import HighSenderAdapter
import T2HighPhysicalScale

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open SharpETH.Compact SharpETH.Ordinary
set_option autoImplicit false
set_option warningAsError true

structure BareParityInput where
  q : NativeIncidenceEnvelope.Query
  positive : 0 < q.n

def BareParityInput.file (a : BareParityInput) := a.q.input
def BareParityInput.scoped (a : BareParityInput) : Ingress :=
  ⟨normalizedQuery a.q,a.positive,highRoot (Nat.clog 2 a.q.n)⟩

/-- No provided tally scale, degree profile, threshold, or high flags.
The actual native query has all these measured from its own bytes;
the preserved original row field is used by the downstream launcher. -/
theorem parity_to_static :
    Computes BareParityInput.file (fun a=>a.scoped.launch.static) := by
  let p := copy BareParityInput.file
  have read : Prints BareParityInput.file (fun a=>tally a.q.n) := p.first
  have sc := highScale_from BareParityInput.file (fun a=>a.q.n) BareParityInput.positive read
  have norm := p.computes.then_ (normalize_query.reindex BareParityInput.q)
  exact (sc.computes.both norm).then_ (actual_parity_static.reindex BareParityInput.scoped)

theorem parity_to_static_source_count (a : BareParityInput) :
    a.scoped.launch.sourceCount = (Query.mk a.q.n a.scoped.high a.q.rows).sourceCount :=
  source_preserved a.q a.scoped.high

#print axioms parity_to_static
#print axioms parity_to_static_source_count
end SharpETH.HighLaunch
