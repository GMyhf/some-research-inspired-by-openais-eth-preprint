import CertifiedFiberTape

noncomputable section
namespace Paper7.DiagonalFrontend.CertifiedFiberTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform Numbers

def first (z : Job) : Fin (h z+1) := FiberSuccessorTape.first (fun a=>h a+1)
  (FiberMatchTape.mask h (fun a=>a.wanted.val) Job.lower ownerAt)
  (FiberMatchTape.live h (fun a=>a.wanted.val) Job.lower ownerAt) z

def result (z : Job) : Nat :=
  if good : (first z).val<h z then z.q.n + z.c[(first z).val] else z.wanted.val

/-- After the live scan, physically read the chosen certificate record
or return to the root; the reported clone ID itself is charged. -/
theorem successor_id : Num raw result := by
  let s := fun z=>pair (raw z) (tally (first z).val)
  have request : Prints raw s := (copy raw).both first_match
  have number : Num s (fun z=>h z) := (copy s).first.then_ count_file
  let inside : Job → Bool := fun z=>decide ((first z).val<h z)
  have flag : Flag s inside := Capped.totalize (lt_ (copy s).second.computes number.computes)
  apply request.then_
  apply chooseOn s _ inside flag
  · let Yes := {z : Job // inside z=true}
    let readRecord (v : Yes) : CertificateTapeLookup.Record :=
      ⟨v.val.c,⟨(first v.val).val,of_decide_eq_true v.property⟩⟩
    let src := fun z : Yes=>s z.val
    have cer : Prints src (CertificateTapeLookup.recordSrc ∘ readRecord) :=
      (copy src).first.first.second.both (copy src).second
    have value := cer.then_ (CertificateTapeLookup.record_value.reindex readRecord)
    have original : Num src (fun z=>z.val.q.n) := by
      have input := (copy src).first.first.first
      exact input.then_ (GlobalLayout.CNFPorts.names.reindex (fun z : Yes=>z.val.q.job))
    apply (Capped.totalize (plus original.computes value.computes)).congr
    intro z
    have fit : (first z.val).val<h z.val := of_decide_eq_true z.property
    change tally (z.val.q.n+z.val.c[(first z.val).val])=tally (result z.val)
    rw [result,dif_pos fit]
  · apply (copy _).first.second.first.congr
    intro z
    have bad : ¬(first z.val).val<h z.val := of_decide_eq_false z.property
    change tally z.val.wanted.val=tally (result z.val)
    rw [result,dif_neg bad]

#print axioms successor_id
end Paper7.DiagonalFrontend.CertifiedFiberTape


