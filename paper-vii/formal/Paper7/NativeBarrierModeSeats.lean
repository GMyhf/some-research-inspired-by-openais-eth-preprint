import Paper7.NativeBarrierProbeColumns
import Paper7.NativeBarrierModePins

/-! Every real nonconstant row and nonzero pinned column belongs to
a diagonal full-label packet. Thus a crossed packet has only all-ones
rows and zero pins, read through the actual seating inverse. -/
namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets ModeLabels SelectedRows
attribute [local instance] Classical.propDecidable
variable {I R:Type} [CommRing R] {k r b:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool)

theorem reserved_symbols (d:Fin (k+1)) (i:I) (bit:Bool):
    symbols (b:=b) d (packetIndex γ copies i) bit=γ d:=by
  simp only [symbols,packetIndex,Equiv.apply_symm_apply]
  split <;> rfl

theorem reserved_empty (d:Fin (k+1)) (i:I) (g:Fin r) (n:ℕ):
    IsEmpty (Target (symbols (b:=b) (r:=r) d) (packetIndex γ copies i) g d.val n):=by
  refine ⟨fun v=>?_⟩
  have hit:dst (symbols d) (packetIndex γ copies i) v.1.val=γ d:=by
    exact reserved_symbols γ copies d i _
  have orig:src (symbols d) (packetIndex γ copies i) v.1.val=γ d:=by
    exact reserved_symbols γ copies d i _
  exact v.1.property.1 (orig.trans (hit.symm.trans v.1.property.2))

theorem crossed_row (d:Fin (k+1)) (p:Fin (pages (k+1) r b)) (j:SourceSeats.Slot (k+1))
    (g:Fin r) (n:ℕ) (v:Target (symbols (b:=b) (r:=r) d) p g d.val n) (bit:Bool):
    row (R:=R) γ copies switch ((seating γ copies).symm (page (k+1) r b p,j)) bit=1:=by
  let e:Wires γ copies:=(seating γ copies).symm (page (k+1) r b p,j)
  have pos:seating γ copies e=(page (k+1) r b p,j):=(seating γ copies).apply_symm_apply _
  change row γ copies switch e bit=1
  cases he:e with
  | inl i=>
    rw [he,data_seat] at pos
    have pk:packetIndex γ copies i=p:=by
      apply (page (k+1) r b).injective
      rw [packetIndex,Equiv.apply_symm_apply]
      exact congrArg Prod.fst pos
    letI:=reserved_empty γ copies d i g n
    exact (isEmptyElim (pk.symm ▸ v))
  | inr z=>
    cases z with
    | inl i=>
      rw [he,pin_seat] at pos
      have pk:packetIndex γ copies i=p:=by
        apply (page (k+1) r b).injective
        rw [packetIndex,Equiv.apply_symm_apply]
        exact congrArg Prod.fst pos
      letI:=reserved_empty γ copies d i g n
      exact (isEmptyElim (pk.symm ▸ v))
    | inr z=>rfl

theorem crossed_column (d:Fin (k+1)) (p:Fin (pages (k+1) r b)) (j:SourceSeats.Slot (k+1))
    (g:Fin r) (n:ℕ) (v:Target (symbols (b:=b) (r:=r) d) p g d.val n) (x:I→Bool):
    filled (pins γ copies switch) x ((seating γ copies).symm (page (k+1) r b p,j))=false:=by
  let e:Wires γ copies:=(seating γ copies).symm (page (k+1) r b p,j)
  have pos:seating γ copies e=(page (k+1) r b p,j):=(seating γ copies).apply_symm_apply _
  change filled (pins γ copies switch) x e=false
  cases he:e with
  | inl i=>
    rw [he,data_seat] at pos
    have pk:packetIndex γ copies i=p:=by
      apply (page (k+1) r b).injective
      rw [packetIndex,Equiv.apply_symm_apply]
      exact congrArg Prod.fst pos
    letI:=reserved_empty γ copies d i g n
    exact (isEmptyElim (pk.symm ▸ v))
  | inr z=>
    cases z with
    | inl i=>
      rw [he,pin_seat] at pos
      have pk:packetIndex γ copies i=p:=by
        apply (page (k+1) r b).injective
        rw [packetIndex,Equiv.apply_symm_apply]
        exact congrArg Prod.fst pos
      letI:=reserved_empty γ copies d i g n
      exact (isEmptyElim (pk.symm ▸ v))
    | inr z=>rfl

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.crossed_row
#print axioms Paper7.NativeBarrierHost.crossed_column
