import HighRowsTrajectory
import HighBranchCall

namespace SharpETH.HighLaunch
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
set_option autoImplicit false
set_option warningAsError true

def BranchCall.rawInput (a : BranchCall) :=
  pair (a.q.raw a.h) a.word

theorem raw_prepare : Computes BranchCall.rawInput BranchCall.input := by
  let p := copy BranchCall.rawInput
  have req : Computes BranchCall.rawInput BranchCall.request :=
    p.first.computes.then_ (actual_prepare.reindex (fun a : BranchCall=>Prep.mk a.q a.h))
  exact req.both p.second.computes

/-- One same physical run derives the residual request from supplied
disjoint high masks and the original row bytes, invokes the dense mode
kernel exactly once under its actual FileCall law, and adds its returned
n+1-bit count. This theorem does not assume a prebuilt residual query. -/
theorem raw_branch_run (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ i : Fin M.k, ∃ A p C e : ℕ,
      ∀ (a : BranchCall) (t W : ℕ),
        FileCall.Returns D d (Fields.word a.request) (Fields.word a.answer) t W →
        let P := A*(a.rawInput.length+1)^p
        let Q := C*(a.input.length+a.answer.length+1)^e
        ∃ u≤P+1+Q+t,
          FileCall.Returns M i (Fields.word a.rawInput) (Fields.word a.output) u
            (max P (Q+W)) := by
  obtain ⟨Z,z,C,e,call_⟩ := actual_call_add D d
  obtain ⟨R,r,A,p,prep⟩ := raw_prepare
  refine ⟨call R r Z,slot r z,A,p,C,e,?_⟩
  intro a t W contract
  obtain ⟨s,hs,prepared⟩ := prep a
  obtain ⟨v,hv,reply⟩ := call_ a t W contract
  obtain ⟨u,hu,out⟩ := FileCall.executed R r Z z _ _ _ _ _ _ _ prepared reply
  exact ⟨u,by omega,out⟩

#print axioms raw_prepare
#print axioms raw_branch_run
end SharpETH.HighLaunch
