import Paper7.NativeBarrierModeSeats

namespace Paper7.NativeBarrierHost
open NativeBarrierSeats ModeLabels
attribute [local instance] Classical.propDecidable
variable {I:Type} {k r b n:ℕ} (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b)

theorem crossed_free (d:Fin (k+1)) (p:Fin (pages (k+1) r b)) (j:SourceSeats.Slot (k+1))
    (g:Fin r) (v:Target (symbols (b:=b) (r:=r) d) p g d.val n):
    ∃u:Free γ copies,(seating γ copies).symm (page (k+1) r b p,j)=.inr (.inr u):=by
  let e:Wires γ copies:=(seating γ copies).symm (page (k+1) r b p,j)
  have pos:seating γ copies e=(page (k+1) r b p,j):=(seating γ copies).apply_symm_apply _
  change ∃u:Free γ copies,e=.inr (.inr u)
  cases he:e with
  | inl i=>
    rw [he,data_seat] at pos
    have pk:packetIndex γ copies i=p:=by
      apply (page (k+1) r b).injective
      rw [packetIndex,Equiv.apply_symm_apply]
      exact congrArg Prod.fst pos
    letI:=reserved_empty γ copies d i g n
    exact isEmptyElim (pk.symm ▸ v)
  | inr z=>
    cases z with
    | inl i=>
      rw [he,pin_seat] at pos
      have pk:packetIndex γ copies i=p:=by
        apply (page (k+1) r b).injective
        rw [packetIndex,Equiv.apply_symm_apply]
        exact congrArg Prod.fst pos
      letI:=reserved_empty γ copies d i g n
      exact isEmptyElim (pk.symm ▸ v)
    | inr u=>exact ⟨u,rfl⟩

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.crossed_free
