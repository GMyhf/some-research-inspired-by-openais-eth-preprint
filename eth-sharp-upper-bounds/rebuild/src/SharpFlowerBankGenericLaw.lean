import SharpFlowerConditionalKernel
import SharpFlowerBankSemantics

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open CanonicalStreamExact CanonicalSource
open SharpETH.GeneralSender.ClauseBank
open SharpUpper.Canonical (source parse parse_source)

def liveClauses {k : ℕ} (x : Legal (k:=k)) : ℕ :=
  (codesRows (normalized x.leafDecode)).length

/-- The selected scorer's actual width is a function of the original
canonical leaf clause count, not a new field on the leaf source. -/
def withAddress {k : ℕ} (width : ℕ→ℕ) (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) : BankContext k :=
  bank x (width (liveClauses x)) pos

theorem withAddress_source {k : ℕ} (width : ℕ→ℕ) (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) :
    source x.vars ((withAddress width x pos).clauses.map (List.map Subtype.val)) =
      tannerSource (normalized x.leafDecode) :=
  bank_source x _ pos

theorem withAddress_count {k : ℕ} (width : ℕ→ℕ) (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) :
    (withAddress width x pos).clauses.length=liveClauses x := by
  have p:=congrArg parse (withAddress_source width x pos)
  change parse (source x.vars ((withAddress width x pos).clauses.map (List.map Subtype.val))) =
    parse (source x.vars (codesRows (normalized x.leafDecode))) at p
  rw [parse_source,parse_source] at p
  have q := congrArg Prod.snd (Option.some.inj p)
  have r := congrArg List.length q
  simpa only [List.length_map,liveClauses] using r

theorem withAddress_w {k : ℕ} (width : ℕ→ℕ) (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) :
    (withAddress width x pos).w=width ((withAddress width x pos).clauses.length) := by
  rw [withAddress_count]
  rfl

theorem withAddress_answer {k : ℕ} (width : ℕ→ℕ) (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) :
    mask (x.vars+1) (withAddress width x pos).satCount = answer (normalized x.leafDecode) := by
  have count := bank_count x (width (liveClauses x)) pos
  change (withAddress width x pos).satCount=weight x.form (fun _=>(1:ℕ)) at count
  rw [count]
  change _=mask (x.vars+1) (weight (relabelRows (normalized x.leafDecode).rows) (fun _=>(1:ℕ)))
  rw [show relabelRows (normalized x.leafDecode).rows=x.form from x.leafDecode_form]
  rfl

/-- Exact source/value transport for the fixed actual live-leaf solver.
The scorer's address width can be selected from the actual clause count,
as in the binary radix controller. No clock, tape, or case is assumed
beyond the explicit true sender FileCall. -/
theorem senderLeafLaw_of_measured_bank {k : ℕ} (D : Decider) (d : Fin D.k)
    (width DT DW : ℕ→ℕ)
    (calls : ∀ (x : Legal (k:=k)),
      x.M=ETHSharpOuter.sourceParameter k x.vars →
      (∀ c H, ¬violation x.form x.M c H) → clean x.form →
      ∀ pos : LeafBypass.Continue (normalized x.leafDecode),
      ∃ t≤DT x.vars, FileCall.Returns D d
        (Fields.word (source x.vars ((withAddress width x pos).clauses.map (List.map Subtype.val))))
        (Fields.word (mask (x.vars+1) (withAddress width x pos).satCount)) t (DW x.vars)) :
    senderLeafLaw k D d DT DW := by
  classical
  intro x m stop c
  dsimp only
  intro good
  have pos : LeafBypass.Continue (normalized x.leafDecode) := by
    unfold liveTag at good
    exact of_decide_eq_true good
  obtain ⟨t,ht,ret⟩:=calls x m stop c pos
  rw [withAddress_source,withAddress_answer] at ret
  exact ⟨t,ht,ret⟩

#print axioms withAddress_source
#print axioms withAddress_count
#print axioms withAddress_w
#print axioms withAddress_answer
#print axioms senderLeafLaw_of_measured_bank
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer

