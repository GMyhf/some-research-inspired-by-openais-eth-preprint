import Paper7.NativeBarrierSeats
import Mathlib.Algebra.BigOperators.Fin

/-! Explicit radix numbering of every original full packet and slot.
The inverse uses quotient and remainder, including every unused unary
seat. The existing packing is retained and related by its page permutation.
No running-time assertion is inferred from the equivalence alone. -/
namespace Paper7.NativeBarrierCode
open SourceSeats (Word Cell Slot)
open NativeBarrierSeats

def word (a r:ℕ):Word a r≃Fin (r^a):=finFunctionFinEquiv

theorem word_read {a r:ℕ} (x:Fin (r^a)) (i:Fin a):
    ((word a r).symm x i).val=x.val/r^i.val%r:=rfl

def cell (a r:ℕ):Cell a r≃Fin (r^a*r^a):=
  (Equiv.prodCongr (word a r) (word a r)).trans finProdFinEquiv

def packet (a r b:ℕ):Page a r b≃Fin (r^a*r^a*b):=
  (Equiv.prodCongr (cell a r) (Equiv.refl (Fin b))).trans finProdFinEquiv

def seat (a r b:ℕ):Seat a r b≃Fin (r^a*r^a*b*2^a):=
  (Equiv.prodCongr (packet a r b) (Equiv.refl (Slot a))).trans finProdFinEquiv

theorem cell_code {a r:ℕ} (z:Cell a r):
    (cell a r z).val=(word a r z.2).val+r^a*(word a r z.1).val:=rfl

theorem packet_code {a r b:ℕ} (z:Page a r b):
    (packet a r b z).val=z.2.val+b*(cell a r z.1).val:=rfl

theorem seat_code {a r b:ℕ} (z:Seat a r b):
    (seat a r b z).val=z.2.val+2^a*(packet a r b z.1).val:=rfl

theorem packet_copy {a r b:ℕ} (x:Fin (r^a*r^a*b)):
    ((packet a r b).symm x).2.val=x.val%b:=rfl

theorem seat_slot {a r b:ℕ} (x:Fin (r^a*r^a*b*2^a)):
    ((seat a r b).symm x).2.val=x.val%2^a:=rfl

theorem page_count (a r b:ℕ):pages a r b=r^a*r^a*b:=by
  simp only [pages,Page,Cell,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

def page (a r b:ℕ):Fin (pages a r b)≃Page a r b:=
  (finCongr (page_count a r b)).trans (packet a r b).symm

noncomputable def sourcePermutation (a r b:ℕ):Fin (pages a r b)≃Fin (pages a r b):=
  (NativeBarrierSeats.page a r b).trans (page a r b).symm

theorem same_page (a r b:ℕ) (i:Fin (pages a r b)):
    page a r b (sourcePermutation a r b i)=NativeBarrierSeats.page a r b i:=
  (page a r b).apply_symm_apply _

theorem same_seat (a r b:ℕ) (i:Fin (pages a r b)) (j:Slot a):
    (page a r b (sourcePermutation a r b i),j)=seatChart a r b ⟨i,j⟩:=by
  rw [same_page]
  rfl

end Paper7.NativeBarrierCode
#print axioms Paper7.NativeBarrierCode.same_seat
