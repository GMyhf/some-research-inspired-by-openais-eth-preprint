import Paper7.FourCloneMomentFirstPorts
import Paper7.FourCloneMomentCNF

/-! Every touched original clone consumes a distinct last-position
column port, even when the underlying ordering is arbitrary and many
seats are padding. Consequently at least 4N-B independent equality
columns are unshifted in any B-packet layout. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B:ℕ} (F:Packing (network G regular R σ) a B)
def unused (u:V×Fin 4):Prop:=∀e:Wire G,owner G regular e=Sum.inl u→¬Routing.last_ F e
def safeSet:Finset (V×Fin 4):=Finset.univ.filter (unused G regular σ F)
theorem at_most_one {e f:Wire G} (he:Routing.last_ F e) (hf:Routing.last_ F f)
    (packet:(F.colWire.symm e).1=(F.colWire.symm f).1):e=f:=by
  obtain ⟨⟨p,i⟩,rfl⟩:=F.colWire.surjective e
  obtain ⟨⟨q,j⟩,rfl⟩:=F.colWire.surjective f
  simp only [Equiv.symm_apply_apply] at packet
  subst q
  let slot:=fun u:Col F.P=>(F.P.colSlot u.1 u.2).val
  have left_:(F.P.colSlot p i).val=2^a-1:=(congrArg slot (F.colWire.symm_apply_apply ⟨p,i⟩)).symm.trans he
  have right_:(F.P.colSlot p j).val=2^a-1:=(congrArg slot (F.colWire.symm_apply_apply ⟨p,j⟩)).symm.trans hf
  exact congrArg (fun k=>F.colWire ⟨p,k⟩) (F.P.col_inj p (Fin.ext (left_.trans right_.symm)))
theorem touched_count:Fintype.card {u:V×Fin 4//¬unused G regular σ F u}≤B:=by
  classical
  let Bad:={u:V×Fin 4//¬unused G regular σ F u}
  have witness(u:Bad):∃e:Wire G,owner G regular e=Sum.inl u.val ∧ Routing.last_ F e:=by
    by_contra! missing
    exact u.property (fun e eq_=>missing e eq_)
  choose wire old shifted using witness
  let ticket:Bad→Fin B:=fun u=>(F.colWire.symm (wire u)).1
  have distinct:Function.Injective ticket:=by
    intro u v same
    have equal:=at_most_one G regular σ F (shifted u) (shifted v) same
    exact Subtype.ext (Sum.inl.inj ((old u).symm.trans ((congrArg (owner G regular) equal).trans (old v))))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ticket distinct
theorem many_unused (M:ℕ) (mass:M=24*Fintype.card V) (certified:B*2^a≤3*M):
    M/6-3*M/2^a≤(safeSet G regular σ F).card:=by
  classical
  have bound:B≤3*M/2^a:=(Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr certified
  have all_:=Fintype.card_subtype_compl (unused G regular σ F)
  have left:(safeSet G regular σ F).card=Fintype.card {u:V×Fin 4//unused G regular σ F u}:=by simp [safeSet,Fintype.card_subtype]
  have inside:Fintype.card {u:V×Fin 4//unused G regular σ F u}≤Fintype.card (V×Fin 4):=Fintype.card_subtype_le _
  simp only [Fintype.card_prod,Fintype.card_fin] at all_ inside
  rw [left];have selected:=touched_count G regular σ F;omega
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.many_unused
