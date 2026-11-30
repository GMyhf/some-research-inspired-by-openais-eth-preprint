import Paper7.AlgebraPermissionUniversalInstance

/-! The number of true column ends in one original group can be read
from the total seat count. The proof removes the fixed first symbol of
the full column word; it applies to every layout with two ends per
column, including the source's own packet permutation. -/
namespace Paper7.PermissionGroupCensus
open SourceSeats PermissionUniversalSeats
open scoped Classical
noncomputable section
abbrev GroupSeats (k r b:ℕ) (g:Fin r):={z:Seat (k+2) r b //(cell z).2 0=g}
def tails (k r b:ℕ) (g:Fin r):GroupSeats k r b g ≃ Word (k+2) r×(Word (k+1) r×(Copies b×Slot (k+2))):=
  let h:{p:Cell (k+2) r×(Copies b×Slot (k+2)) // p.1.2 0=g} ≃ _ := {
    toFun:=fun p=>(p.val.1.1,Fin.tail p.val.1.2,p.val.2)
    invFun:=fun q=>⟨((q.1,Fin.cons g q.2.1),q.2.2),by simp⟩
    left_inv:=by
      rintro ⟨⟨⟨u,v⟩,z⟩,hv⟩;apply Subtype.ext
      apply congrArg (fun f:Word (k+2) r=>((u,f),z));funext i
      refine Fin.cases ?_ (fun _=>rfl) i
      exact hv.symm
    right_inv:=fun _=>rfl }
  (Equiv.subtypeEquiv (chart (k+2) r b) (fun _=>Iff.rfl)).trans h

theorem marginal (k r b:ℕ) (g:Fin r):r*Fintype.card (GroupSeats k r b g)=Fintype.card (Seat (k+2) r b):=by
  rw [Fintype.card_congr (tails k r b g)]
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show r^(k+2)=r^(k+1)*r by exact pow_succ ..];ring

variable {W:Type} [Fintype W] {k r b:ℕ}
def paired (ports:W×Bool≃Seat (k+2) r b) (group:W→Fin r)
    (same:∀i s,(cell (ports (i,s))).2 0=group i) (g:Fin r):
    {i:W //group i=g}×Bool≃GroupSeats k r b g where
  toFun q:=⟨ports (q.1.val,q.2),(same _ _).trans q.1.property⟩
  invFun z:=let t:=ports.symm z.val
    (⟨t.1,(same t.1 t.2).symm.trans (by rw [Prod.mk.eta,Equiv.apply_symm_apply];exact z.property)⟩,t.2)
  left_inv q:=by rcases q with ⟨⟨i,h⟩,s⟩;simp only [Equiv.symm_apply_apply]
  right_inv z:=by apply Subtype.ext;exact ports.apply_symm_apply z.val

theorem columns (ports:W×Bool≃Seat (k+2) r b) (group:W→Fin r)
    (same:∀i s,(cell (ports (i,s))).2 0=group i) (g:Fin r):
    (2*r)*Fintype.card {i:W //group i=g}=Fintype.card (Seat (k+2) r b):=by
  have n:=Fintype.card_congr (paired ports group same g)
  rw [Fintype.card_prod,Fintype.card_bool] at n
  calc (2*r)*Fintype.card {i:W //group i=g}=r*(Fintype.card {i:W //group i=g}*2):=by ring
       _=_:=by rw [n,marginal]

#print axioms columns
end
end Paper7.PermissionGroupCensus
