import Paper7.OrdinaryMenuExplicitCNFCap

/-! Numerical addresses carry four literal fields. Transporting the private type proofs of a probe, coefficient or bit leaves those fields unchanged. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.AddressFields
open NativeDfsControl NativeDfsControl.Files

theorem request (T:Files.Word→Bool) (w:Files.Word) {t t' p p' c c' i i':ℕ}
    (node:t=t') (probe:p=p') (coordinate:c=c') (digit:i=i'):
    T (address w (tally t) (tally p) (tally c) (tally i))=
      T (address w (tally t') (tally p') (tally c') (tally i')):=by
  cases node
  cases probe
  cases coordinate
  cases digit
  rfl

theorem ticket_number {X:Type} (N:X→ℕ) (x:X) {n:ℕ} (h:n=N x) (k:Fin n):
    (⟨x,Fin.cast h k⟩:(y:X)×Fin (N y)).2.val=k.val:=Fin.coe_cast h k

theorem read_cast (F:ℕ→ℕ→Bool) {e e' w w':ℕ} (basis:e=e') (width:w=w') (c:Fin e) (i:Fin w):
    F (Fin.cast basis c).val (Fin.cast width i).val=F c.val i.val:=
  congrArg₂ F (Fin.coe_cast basis c) (Fin.coe_cast width i)

#print axioms request
#print axioms ticket_number
#print axioms read_cast
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.AddressFields
