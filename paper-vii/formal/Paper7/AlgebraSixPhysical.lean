import Paper7.AlgebraSixSwitch
import Paper7.AlgebraSourceSeating

/-! Actual consecutive six-slot blocks with arbitrary relabelling and
singleton connectors. The repeated-permission CNF realizes their count. -/

namespace Paper7.SixSwitch
open Equiv Equiv.Perm HCPermissions OrdinaryPermissions HamiltonianWitness PermanentEncoding
open scoped Classical BigOperators
variable {N k K:ℕ}

def index (fit:6*k≤N) (p:Fin k×Fin 6):Fin N:=⟨6*p.1.val+p.2.val,by have:=p.1.isLt;have:=p.2.isLt;omega⟩

theorem index_inj (fit:6*k≤N):Function.Injective (index fit):=by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have h:=congrArg Fin.val e;change 6*a.val+i.val=6*b.val+j.val at h
  apply Prod.ext
  · apply Fin.ext;change a.val=b.val;omega
  · apply Fin.ext;change i.val=j.val;omega

private theorem rotate_succ {q N:ℕ} (h:q+1<N):
    finRotate N (⟨q,by omega⟩:Fin N)=⟨q+1,h⟩:=by
  cases N with
  | zero=>omega
  | succ n=>exact finRotate_of_lt (by omega)

noncomputable def ring (fit:6*k≤N) (σ:Perm (Fin N)):Blocks (Fin k) (Fin N) where
  port:=⟨σ ∘ index fit,σ.injective.comp (index_inj fit)⟩
  tour:=σ*finRotate N*σ⁻¹
  next_in:=by
    intro b i
    change (σ*finRotate N*σ⁻¹) (σ (index fit (b,i.castSucc)))=σ (index fit (b,i.succ))
    simp only [Perm.mul_apply,Perm.inv_apply_self,σ.injective.eq_iff]
    exact rotate_succ (show 6*b.val+i.val+1<N by have:=b.isLt;have:=i.isLt;omega)
  spanning:=by simpa [Set.image_univ] using (RootedWalk.rotation_spans N).conj (g:=σ)

theorem loopless {B:Type} [Fintype B] [DecidableEq B] (S:Blocks B (Fin N))
    (nofix:∀u,S.tour u≠u) (u w:Fin N) (h:edge S u w):HCSwitch.loopless N u w=true:=by
  apply decide_eq_true
  intro he;subst w
  by_cases other:Other S u
  · exact nofix u ((h.2 other).symm)
  · simp only [Other,not_forall,not_not] at other
    obtain ⟨b,i,rfl⟩:=other
    rcases h.1 b i rfl with l|r
    · exact tails_move i false (vertex_inj S b l)
    · exact tails_move i true (vertex_inj S b r)

noncomputable def realization (fit:6*k≤N) (port:Fin k×Fin 6 ↪ Fin N):Perm (Fin N) :=
  SourceSeats.complete (Equiv.refl _) ⟨index fit,index_inj fit⟩ port

theorem realizes (fit:6*k≤N) (port:Fin k×Fin 6 ↪ Fin N) (b:Fin k) (i:Fin 6):
    v (ring fit (realization fit port)) b i=port (b,i):=
  SourceSeats.prescribed (Equiv.refl _) ⟨index fit,index_inj fit⟩ port (b,i)

theorem ordinary (rep:Edge (HCSwitch.loopless N)→Fin K) (root:Fin N) (hN:2≤N) (fit:6*k≤N)
    (σ:Perm (Fin N)) (sign:Fin k→Bool→Bool):
    Fintype.card (model (immutable (HCSwitch.loopless N) root (bits (fun _=>true)
      (fun e j=>if j=rep e then decide (enabled (ring fit σ) sign e.val.1 e.val.2) else true))))=
        ∏b,((sign b false).toNat+(sign b true).toNat) := by
  let S:=ring fit σ
  let P:=enabled S sign
  let legal:=HCSwitch.filtered (HCSwitch.loopless N) P (fun u w h=>loopless S (HCSwitch.avoids_self hN σ) u w h.1)
  apply (full_cube (HCSwitch.loopless N) root rep (fun e=>decide (P e.val.1 e.val.2))).trans
  rw [Fintype.card_congr (legal.trans (paths S sign).symm),Fintype.card_pi]
  exact Finset.prod_congr rfl fun _ _=>HCSwitch.local_choices _

#print axioms ring
#print axioms realizes
#print axioms ordinary
end Paper7.SixSwitch
