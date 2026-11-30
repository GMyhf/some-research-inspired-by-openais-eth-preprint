import Paper7.OrdinaryMenuVerifierClones
import Paper7.OrdinaryMenuRootGrid
import Paper7.GlobalLayoutCNFPadDegree

/-! Supply the directly printed verifier formula to the original active
ordinary layout. A fixed family of positive singletons reaches each fixed
public threshold and extends each satisfying assignment uniquely. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.VerifierMenu
open Layout Layout.RootJob GlobalLayout CNFCloning OrdinaryPermissions
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def form (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):CNFPorts.Form:=
  ⟨CNFRoot.job V c d live x,VerifierClones.measured V c d live x⟩
def padded (δ:ℕ) (p:CNFPorts.Form):CNFPorts.Form:=CNFPadded.form p (2^(minimum δ))

theorem attained (δ:ℕ) (p:CNFPorts.Form):minimum δ≤lam (padded δ p).val:=by
  let q:Formula:=(padded δ p).val
  have capacity:2^(minimum δ)≤q.n:=Nat.le_add_left _ _
  have room:=(PermissionUniversalSchedule.sizes (s0 q) (length_ q)).2.1
  have old:q.n≤64*PermissionUniversalSchedule.input (s0 q) (length_ q):=by
    unfold s0 PermissionUniversalSchedule.input
    omega
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp ((capacity.trans old).trans room)

theorem degree (δ:ℕ) (three:3≤δ) (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):
    ∀i,Fintype.card (Fiber (padded δ (form V c d live x)).val.F i)≤δ:=
  fun i=>(CNFPadded.degree (form V c d live x) (2^(minimum δ))
    (fun j=>(VerifierClones.occurrences V c d live x j).2) i).trans three

def root (δ:ℕ) (three:3≤δ) (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):RootJob δ:=
  let p:=form V c d live x
  let h:=attained δ p
  let bounded:=degree δ three V c d live x
  ⟨layoutOf (padded δ p).val δ three bounded ((Nat.le_max_left _ _).trans h),bounded,h⟩

theorem declared (δ:ℕ) (three:3≤δ) (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):
    (root δ three V c d live x).l.p.n≤(CNFPad.raw (root δ three V c d live x).l.p).length:=
  (padded δ (form V c d live x)).property

theorem printed (δ:ℕ) (three:3≤δ) (V:Verifier) (c d:ℕ) (live:0<c):
    Prints Fields.bits (fun x=>(root δ three V c d live x).raw):=by
  let p:=form V c d live
  have old:Prints Fields.bits (CNFPorts.source∘p):=VerifierClones.written V c d live
  have fresh:=old.then_ ((CNFPadded.written (2^(minimum δ))).reindex p)
  have n:=old.then_ (CNFPorts.names.reindex p)
  exact (n.tallyAdd (constant _ (tally (2^(minimum δ))))).both fresh

theorem value (δ:ℕ) (three:3≤δ) (V:Verifier) (c d:ℕ) (live:0<c) (x:Input):
    (root δ three V c d live x).models=paths V c d x:=by
  let p:=form V c d live x
  change Fintype.card (model (padded δ p).val.F)=_
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.card_congr (CNFPadded.models p.val.F (2^(minimum δ)))).trans (VerifierClones.counted V c d live x)

#print axioms attained
#print axioms degree
#print axioms printed
#print axioms value
end Paper7.OrdinaryMenuPublic.LiteralFiles.VerifierMenu
