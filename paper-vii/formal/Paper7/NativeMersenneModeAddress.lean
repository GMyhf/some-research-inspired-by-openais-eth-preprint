import Paper7.NativeMersenneHistograms
import Paper7.NativeMersenneRestricted
import Paper7.FinitePrecisionSelectedRows
import Paper7.NativeMersenneParityRows

/-! Inject the subtable directly into the printed target-address types
of the original selected packet recurrence. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativePackets ModeLabels SelectedRows
open scoped BigOperators

theorem source_zero (s:Symbols B groups) (p:Fin B):src s p (0:Tile 0)=s p false:=by simp [src,digit]
theorem target_zero (s:Symbols B groups) (p:Fin B):dst s p (0:Tile 0)=s p true:=by simp [dst,digit]

def targetPort (s:Symbols B groups) (p:Fin B) (cross:s p false≠s p true) (room:2*k≤n):
    Fin (2*k)↪Target s p (s p true) 0 n where
  toFun b:=(⟨0,⟨(source_zero s p) ▸ cross,target_zero s p⟩⟩,b.castLE room)
  inj' :=fun _ _ eq_=>Fin.ext (congrArg (fun q:Target s p (s p true) 0 n=>q.2.val) eq_)

abbrev Picked (s:Symbols B groups):={p:Fin B // s p false≠s p true}

def chosenAddress (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):Address s 0 n:=
  fun p g=>if cross:s p false≠s p true then if eq_:g=s p true then
      eq_.symm ▸ histogram ((targetPort s p cross room)∘labelFor (β ⟨p,cross⟩)) else 0 else 0

theorem chosen_at (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k)
    (p:Fin B) (cross:s p false≠s p true):
    chosenAddress s room β p (s p true)=histogram ((targetPort s p cross room)∘labelFor (β ⟨p,cross⟩)):=by
  simp [chosenAddress,cross]

theorem other_at (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k)
    (p:Fin B) (g:Fin groups) (neq:g≠s p true):
    chosenAddress s room β p g=0:=by simp [chosenAddress,neq]

theorem fixed_zero (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k)
    (p:Fin B) (same:s p false=s p true) (g:Fin groups):
    chosenAddress s room β p g=0:=by simp [chosenAddress,same]

theorem is_injective (s:Symbols B groups) (room:2*k≤n):
    Function.Injective (chosenAddress s room):=by
  intro β γ eq_;funext p;apply Subtype.ext
  rw [←realizes (β p),←realizes (γ p)]
  apply (histogram_eq_iff ..).mpr
  apply (equal_embedded (targetPort s p.val p.property room) ..).mp
  apply (histogram_eq_iff ..).mp
  simpa only [chosen_at s room _ p.val p.property] using congrArg (fun A:Address s 0 n=>A p.val (s p.val true)) eq_

theorem only_tile (s:Symbols B groups) (p:Fin B)
    (v:Target s p (s p true) 0 n):v.1.val=0:=by
  have other:=v.1.property.1
  have h:v.1.val.val<2:=v.1.val.isLt
  apply Fin.ext;change v.1.val.val=0
  by_contra! neq;have bit:v.1.val.val=1:=by omega
  have g:src s p v.1.val=s p true:=by simp [src,digit,bit]
  exact other g

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.is_injective
