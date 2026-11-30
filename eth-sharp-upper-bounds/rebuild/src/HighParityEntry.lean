import HighParityMeasured
import HighRawScalarABI

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Compact
set_option warningAsError true
set_option autoImplicit false

/-- Actual raw parity-query count entry: normalization, exact measured high
flags, assignment traversal, and n+1-bit exact source scalar. A kernel
contract applies only to the genuine normalized residual mode queries,
which separately satisfy measured_low_degree. -/
theorem from_raw_parity (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ B b A a C c E e : ℕ,
      ∀ (x : BareParityInput) (T W : ℕ),
      (∀ i : Fin (2^Width x.scoped.launch), ∃ t ≤ T,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) ((x.scoped.launch).modeQuery
            (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (NativeSourceCount.sourceCount (x.scoped.launch.modeQuery
              (branchAt x.scoped.launch i))))) t W) →
      let Q := x.scoped.launch
      let P := B*(Q.static.length+1)^b
      let R := A*(Q.static.length+1)^a
      let L := C*(Q.static.length+Q.n+Width Q+1)^c
      let S := E*(x.file.length+1)^e
      ∃ u ≤ S+R+P+2^Q.H.card*(P+28*T)+L+3,
        FileCall.Returns M o (Fields.word x.file)
          (Fields.word (lowBits (x.q.n+1) (NativeSourceCount.sourceCount x.q))) u
            (max S (max R (max (P+16*W) L))) := by
  obtain ⟨V,v,B,b,A,a,C,c,E,e,run⟩ := call_from_sender BareParityInput.file
    (fun x=>x.scoped.launch) parity_to_static D d
  refine ⟨V,v,B,b,A,a,C,c,E,e,?_⟩
  intro x T W kernel
  have answer := run x T W kernel
  simpa only [parity_to_static_source_count,raw_count_eq_native] using answer

#print axioms from_raw_parity
end SharpETH.HighLaunch
