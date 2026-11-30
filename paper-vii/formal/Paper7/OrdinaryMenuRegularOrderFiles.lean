import Paper7.OrdinaryMenuNearPowerCopies
import Paper7.NativePublicNumberArithmetic

/-! Compute the exact ordinary integer block count and public logarithm from the original cubic vertex-count field. -/
namespace Paper7.OrdinaryMenuDiagonal.RegularOrder
open NativeDfsControl NativeDfsControl.Files NativePublicNumbers GlobalParityPrintedPadding

theorem public_numbers {α:Type} (s:α→Word) (n:α→ℕ) (paid:Prints s (fun x=>tally (n x))):
    Prints s (fun x=>tally (q (n x))) ∧ Prints s (fun x=>tally (blocks (n x))):=by
  let A:=fun x=>n x+2
  have cap:Prints s (fun x=>tally (A x)):=add s n (fun _=>2) paid (constant s (tally 2))
  have e:Prints s (fun x=>tally (q (n x))):=logarithm_from s A (fun _=>by dsimp [A];omega) cap
  have bound (x:α):2^q (n x)≤2*A x:=by
    have h:=(parameters (n x)).2.2.1
    rw [(parameters (n x)).2.1] at h;exact h.le
  have top:=power_from s (fun x=>q (n x)) (fun x=>2*A x) bound e (scale s 2 A cap)
  have slack:=sub s (fun x=>2^q (n x)-2) n (sub s (fun x=>2^q (n x)) (fun _=>2) top (constant s (tally 2))) paid
  exact ⟨e,quotient_from s _ (fun _=>80) (fun _=>(by decide : 0<80)) slack (constant s (tally 80))⟩
#print axioms public_numbers
end Paper7.OrdinaryMenuDiagonal.RegularOrder
