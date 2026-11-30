import Paper7.NativeBarrierAllMenu
import Paper7.NativePhysicalAddressSheet

/-! An original address touches a group exactly when a nonzero
compact exponent lies in a packet whose two printed symbols include
that group. No replicated group bank is needed for this decision. -/
namespace Paper7.NativeBarrierAddress
open ModeLabels SelectedRows NativePhysicalSlots NativeOriginalSourceFactors
attribute [local instance] Classical.propDecidable

def Incident {B d n:ℕ} (s:Symbols B 64) (β:Address s d n) (g:Fin 64):Prop:=
  (∃p,β p g≠0) ∨ ∃(p:Fin B) (h:Fin 64) (v:Target s p h d n),
    src s p v.1.val=g ∧ (β p h) v≠0

theorem symbols_either (s:Symbols B 64) (p:Fin B) (r:Tile d) (g:Fin 64):
    (dst s p r=g ∨ src s p r=g)↔(s p false=g ∨ s p true=g):=by
  unfold src dst
  cases digit d r.val <;> simp only [Bool.not_false,Bool.not_true]
  exact or_comm

theorem compact {B d n:ℕ} (s:Symbols B 64) (β:Address s d n) (g:Fin 64):
    Incident s β g↔∃(p:Fin B) (r:Tile d) (k:Fin n),
      exponent s β p r k≠0 ∧ (s p false=g ∨ s p true=g):=by
  constructor
  · intro hit
    rcases hit with ⟨p,positive⟩|⟨p,h,v,owner,positive⟩
    · have point:∃v,β p g v≠0:=by
        by_contra no
        apply positive
        ext v
        by_contra hn
        exact no ⟨v,hn⟩
      obtain ⟨v,hv⟩:=point
      refine ⟨p,v.1.val,v.2,?_,(symbols_either s p v.1.val g).mp (.inl v.1.property.2)⟩
      unfold exponent
      rw [v.1.property.2,dense,dif_pos v.1.property]
      exact hv
    · refine ⟨p,v.1.val,v.2,?_,(symbols_either s p v.1.val g).mp (.inr owner)⟩
      unfold exponent
      rw [v.1.property.2,dense,dif_pos v.1.property]
      exact positive
  · rintro ⟨p,r,k,positive,owner⟩
    have cross:Crossing s p (dst s p r) r:=by
      by_contra no
      exact positive (by simp only [exponent,dense,dif_neg no])
    let v:Target s p (dst s p r) d n:=(⟨r,cross⟩,k)
    have pv:β p (dst s p r) v≠0:=by
      simpa only [exponent,dense,dif_pos cross] using positive
    rcases (symbols_either s p r g).mpr owner with same|same
    · subst g
      left
      refine ⟨p,?_⟩
      intro zero
      apply pv
      rw [zero]
      rfl
    · exact .inr ⟨p,dst s p r,v,same,pv⟩

theorem host {k b n:ℕ} (d:Fin (k+1))
    (β:Address (NativeBarrierSeats.symbols (b:=b) (r:=64) d) d.val n) (g:Fin 64):
    NativeBarrierHost.incident d β g↔Incident (NativeBarrierSeats.symbols d) β g:=Iff.rfl

end Paper7.NativeBarrierAddress
#print axioms Paper7.NativeBarrierAddress.compact
