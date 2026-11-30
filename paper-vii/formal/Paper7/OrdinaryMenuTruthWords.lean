import Paper7.NativeDfsPublicProbeSource
import Paper7.WordClassPhysicalLists

/-! Encode the two truth values and the sum of two compatible copy
states in the field, word precision and jet length carried in the
actual probe header. These programs are shared by both layouts. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe.TruthWords
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {X : Type} {src : X→Files.Word} (d : X→Probe.Data)
abbrev Ring (x : X) := Element (d x).s (d x).w (d x).ell
def encode (x : X) (v : Ring d x) := block (d x).s (d x).w (d x).ell v
def shape (x : X) : Bare.Problem := ⟨[],(d x).s,(d x).w,(d x).ell,0,0⟩
variable (header : Prints src (Probe.Data.source∘d))
include header in
theorem seed : Prints src (Bare.Problem.source∘shape d) := by
  let zero:=constant src ([]:Files.Word)
  exact zero.both ((header.then_ ((Probe.fixed 0).reindex d)).both
    ((header.then_ ((Probe.fixed 1).reindex d)).both ((header.then_ ((Probe.fixed 2).reindex d)).both (zero.both zero))))
include header in
theorem literal (b : Bool) : Prints src (fun x=>encode d x (if b then 1 else 0)) :=
  (seed d header).then_ ((Bare.neutral b).reindex (shape d))
include header in
theorem indicator (p : X→Prop) [∀x,Decidable (p x)] (flag : Flag src (fun x=>decide (p x))) :
    Prints src (fun x=>encode d x (if p x then 1 else 0)) := by
  apply (MaskFile.choose flag (literal d header true) (literal d header false)).congr
  intro x
  by_cases yes:p x <;>simp [yes]
include header in
theorem sum_ (p : Bool→X→Prop) [∀b x,Decidable (p b x)]
    (flags : ∀b,Flag src (fun x=>decide (p b x))) :
    Prints src (fun x=>encode d x ((if p false x then 1 else 0)+(if p true x then 1 else 0))) := by
  let term:=fun (b:Bool) (x:X)=>if p b x then (1:Ring d x) else 0
  have bit (b:Bool) : Prints src (fun x=>encode d x (term b x)) := indicator d header (p b) (flags b)
  let fields:= (seed d header).then_ ((emits_header Bare.Problem.source (by decide:5≤252)
    (fun x=>Bare.fields x 2) (Bare.measured 2) 5 le_rfl).reindex (shape d))
  apply (computed false (fun x=>(d x).s) (fun x=>(d x).w) (fun x=>(d x).ell) (term false) (term true)
    fields (bit false) (bit true)).congr
  intro x
  rfl

end Paper7.OrdinaryMenuProbe.TruthWords
#print axioms Paper7.OrdinaryMenuProbe.TruthWords.literal
#print axioms Paper7.OrdinaryMenuProbe.TruthWords.sum_
