import ClauseReverse
import PhysicalGreedyLoop

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy

structure FinishedRank where
  width : Nat
  chosen : Nat
  chosen_fit : chosen<2^width

def FinishedRank.src (a : FinishedRank) := mask (a.width+1) a.chosen
def FinishedRank.out (a : FinishedRank) := mask a.width a.chosen

theorem removed_guard (a : FinishedRank) :
    a.src = a.out ++ [false] := by
  unfold FinishedRank.src FinishedRank.out mask
  rw [low_digits,low_digits,List.ofFn_succ_last]
  have bit : a.chosen.testBit (Fin.last a.width).val=false :=
    Nat.testBit_lt_two_pow a.chosen_fit
  rw [bit]
  rfl

/-- Physically remove the exclusive-bound guard cell from the selected
matrix rank word; the output is precisely the packed matrix, not advice. -/
theorem actual_selected_payload : Computes FinishedRank.src FinishedRank.out := by
  have reversed : Computes FinishedRank.src (fun a=>false::a.out.reverse) := by
    apply (actual_reverse.reindex FinishedRank.src).congr
    intro a
    change a.src.reverse = false::a.out.reverse
    rw [removed_guard,List.reverse_append]
    rfl
  exact reversed.then_ ((dropOne (fun _ : FinishedRank=>false)
    (fun a=>a.out.reverse)).computes.then_
      ((actual_reverse.reindex (fun a : FinishedRank=>a.out.reverse)).congr
        (fun a=>List.reverse_reverse a.out)))

theorem actual_bank_matrix {α : Type} (s : α→Bank) (a : α→FinishedRank)
    (wire : ∀ x,(s x).incumbentRank=(a x).src) :
    Computes (fun x=>(s x).encode) (fun x=>(a x).out) := by
  have read : Prints (fun x=>(s x).encode) (fun x=>(a x).src) :=
    (copy (fun x=>(s x).encode)).second.first.congr wire
  exact read.computes.then_ (actual_selected_payload.reindex a)

#print axioms removed_guard
#print axioms actual_selected_payload
#print axioms actual_bank_matrix
end SharpETH.GeneralSender.ClauseBank

