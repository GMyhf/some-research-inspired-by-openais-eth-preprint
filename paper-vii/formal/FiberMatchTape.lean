import FiberSuccessorTape
import Paper7.NativeDfsLeafMaskFile

noncomputable section
namespace Paper7.DiagonalFrontend.FiberMatchTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open MainUniform Numbers

variable {A : Type} (raw : A→Word) (h : A→Nat)

abbrev Probe (h : A→Nat) := At (fun a=>h a+1)
abbrev Inside (h : A→Nat) := { z : Probe h // z.2.val < h z.1 }

def mask (h wanted lower : A→Nat) (own : Inside h→Nat)
    (a : A) (i : Fin (h a+1)) : Bool :=
  if fit : i.val<h a then decide (lower a ≤ i.val ∧ own ⟨⟨a,i⟩,fit⟩=wanted a)
  else true

/-- The reserved last position is always live, and represents wrap. -/
theorem live (wanted lower : A→Nat) (own : Inside h→Nat) (a : A) :
    0<(NativePhysicalSlots.slots (mask h wanted lower own a)).length := by
  apply List.length_pos_of_mem (a:=Fin.last (h a))
  apply (NativePhysicalSlots.member _ _).mpr
  change (if fit : h a<h a then _ else true)=true
  rw [dif_neg (Nat.lt_irrefl _)]

/-- The actual branch emits one flag for the native range probe: the
matching owner at/after lower, or the public final wrap sentinel. -/
theorem flag_file (hFile : Num raw h) (wanted lower : A→Nat) (own : Inside h→Nat)
    (wFile : Num raw wanted) (lFile : Num raw lower)
    (ownFile : Num (fun z : Inside h=>indexed raw (fun a=>h a+1) z.1) own) :
    Flag (indexed raw (fun a=>h a+1)) (fun z=>mask h wanted lower own z.1 z.2) := by
  let input := indexed raw (fun a=>h a+1)
  let inside := fun z : Probe h => decide (z.2.val<h z.1)
  have count₀ := (copy input).first.then_ (hFile.reindex Sigma.fst)
  have tag : Flag input inside := Capped.totalize (lt_ (copy input).second.computes count₀.computes)
  apply chooseOn input _ inside tag
  · let yes := {z : Probe h // inside z=true}
    let picked (z : yes) : Inside h := ⟨z.val,of_decide_eq_true z.property⟩
    let s := fun z : yes=>input z.val
    let fold := fun z : yes=>z.val.1
    have orderFile : Flag s (fun z=>decide (z.val.2.val < lower (fold z))) :=
      Capped.totalize (lt_ (copy s).second.computes
        ((copy s).first.then_ (lFile.reindex fold)).computes)
    have ownerMatch : Flag s (fun z=>decide (own (picked z)=wanted (fold z))) :=
      Capped.totalize (equals (ownFile.reindex picked).computes
        ((copy s).first.then_ (wFile.reindex fold)).computes)
    apply (NativeDfsLeaf.MaskFile.choose orderFile (constant s [false]) ownerMatch).congr
    intro z
    change (if decide (z.val.2.val < lower z.val.1) then [false]
      else [decide (own (picked z)=wanted z.val.1)]) =
        [mask h wanted lower own z.val.1 z.val.2]
    have good : z.val.2.val < h z.val.1 := (picked z).property
    unfold mask
    rw [dif_pos good]
    by_cases small : z.val.2.val < lower (fold z)
    · have no : ¬lower (fold z)≤z.val.2.val := by omega
      simp [small,no,fold]
    · have yes_ : lower (fold z)≤z.val.2.val := by omega
      simp [small,yes_,fold,picked]
  · apply (constant _ [true]).congr
    intro z
    change [true]=[mask h wanted lower own z.val.1 z.val.2]
    have bad : ¬z.val.2.val<h z.val.1 := of_decide_eq_false z.property
    unfold mask
    rw [dif_neg bad]

theorem find_first (hFile : Num raw h) (wanted lower : A→Nat) (own : Inside h→Nat)
    (wFile : Num raw wanted) (lFile : Num raw lower)
    (ownFile : Num (fun z : Inside h=>indexed raw (fun a=>h a+1) z.1) own) :
    Num raw (fun a=>(FiberSuccessorTape.first (fun a=>h a+1)
      (mask h wanted lower own) (live h wanted lower own) a).val) :=
  FiberSuccessorTape.first_file raw _ _ hFile.successor
    (flag_file raw h hFile wanted lower own wFile lFile ownFile) (live h wanted lower own)

#print axioms flag_file
#print axioms find_first
end Paper7.DiagonalFrontend.FiberMatchTape

