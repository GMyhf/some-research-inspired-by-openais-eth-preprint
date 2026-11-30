import HighStaticLauncher
import HighModeSourceABI

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Compact
set_option autoImplicit false
set_option warningAsError true

/-- Exact sender boundary: this wrapper consumes the same physical sender
bytes exposed by the integration and requires an actual polynomial high-flag
assembler.  It neither assumes known residual queries nor grants free
access to a high set inferred from the original signed CNF. -/
theorem call_from_sender {Q : Type} (source : Q → List Bool) (q : Q → Query)
    (ingress : Computes source (fun a=> (q a).static))
    (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ B b A a C c E e : ℕ,
      ∀ (x : Q) (T W : ℕ),
      (∀ i : Fin (2^Width (q x)), ∃ t≤T,
        FileCall.Returns D d
          (Fields.word (pair (tally (q x).n) ((q x).modeQuery (branchAt (q x) i)).input))
          (Fields.word (lowBits ((q x).n+1)
            (NativeSourceCount.sourceCount ((q x).modeQuery (branchAt (q x) i))))) t W) →
      let P := B*((q x).static.length+1)^b
      let R := A*((q x).static.length+1)^a
      let L := C*((q x).static.length+(q x).n+Width (q x)+1)^c
      let S := E*((source x).length+1)^e
      ∃ u≤S+R+P+2^(q x).H.card*(P+28*T)+L+3,
        FileCall.Returns M o (Fields.word (source x))
          (Fields.word (lowBits ((q x).n+1) (q x).sourceCount)) u
            (max S (max R (max (P+16*W) L))) := by
  obtain ⟨G,g,E,e,pre⟩ := ingress
  obtain ⟨V,v,B,b,A,a,C,c,run⟩ := from_static_rows D d
  refine ⟨call G g V,slot g v,B,b,A,a,C,c,E,e,?_⟩
  intro x T W kernel
  have bridge (i : Fin (2^Width (q x))) :
      ∃ t≤T, FileCall.Returns D d
         (Fields.word (branchFor ⟨q x,i⟩).request)
         (Fields.word (branchFor ⟨q x,i⟩).answer) t W := by
    simpa only [BranchCall.request,BranchCall.answer,branchFor,mode_query_count,mode_query_file] using kernel i
  obtain ⟨s,hs,first⟩ := pre x
  obtain ⟨t,ht,last⟩ := run (q x) T W bridge
  obtain ⟨w,hw,done_⟩ := FileCall.executed G g V v _ _ _ _ _ _ _
    first last
  exact ⟨w,by omega,done_⟩

#print axioms call_from_sender
end SharpETH.HighLaunch
