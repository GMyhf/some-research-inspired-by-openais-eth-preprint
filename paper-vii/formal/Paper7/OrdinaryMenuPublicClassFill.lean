import Paper7.OrdinaryMenuPublicRank
import Paper7.AlgebraClauseHost

/-! Pair the odd loads in the actual input ordering of the row words.
The remaining units are indexed directly by their column, row and copy.
The construction preserves the prescribed common full-class occupancy. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceFilling SourceHost
open scoped Classical BigOperators
variable {W C:Type} [Fintype W] [Fintype C] [DecidableEq W] [DecidableEq C]
variable (w:Order W) (L:W→C→ℕ) (ev:∀c,Even (∑r,L r c))
def matched (c:C):Pairs L c×Bool≃OddRows L c:=
  Order.equal ((Order.fin _).prod Order.bool) (w.restrict (fun r=>Odd (L r c))) (by
    obtain ⟨v,hv⟩:=odd_count L c (ev c)
    simp only [Pairs,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)
def newLeft (H:ℕ):New L H→Bool→W:=
  Sum.elim (fun q b=>(matched w L ev q.1 (q.2,b)).val) (fun q _=>q.2.1)
def assigned (c:C) (i:Pairs L c×Bool):Pairs L c×Bool:=(pairRows L c (ev c)).symm (matched w L ev c i)
def permutation (H:ℕ):New L H×Bool≃New L H×Bool where
  toFun z:=match z with
    | (.inl ⟨c,i⟩,b)=>let v:=assigned w L ev c (i,b);(.inl ⟨c,v.1⟩,v.2)
    | (.inr u,b)=>(.inr u,b)
  invFun z:=match z with
    | (.inl ⟨c,i⟩,b)=>let v:=(matched w L ev c).symm (pairRows L c (ev c) (i,b));(.inl ⟨c,v.1⟩,v.2)
    | (.inr u,b)=>(.inr u,b)
  left_inv:=by rintro ⟨(⟨c,i⟩|u),b⟩ <;>simp [assigned]
  right_inv:=by rintro ⟨(⟨c,i⟩|u),b⟩ <;>simp [assigned]

omit [Fintype C] [DecidableEq W] [DecidableEq C] in
theorem location (H:ℕ) (z:New L H×Bool):
    newRow L ev H ((permutation w L ev H z).1) ((permutation w L ev H z).2)=newLeft w L ev H z.1 z.2 ∧
      newCol L H ((permutation w L ev H z).1)=newCol L H z.1:=by
  rcases z with ⟨e,b⟩;cases e with
  | inl v=>rcases v with ⟨c,i⟩;simp [permutation,assigned,newRow,newLeft,newCol]
  | inr v=>exact ⟨rfl,rfl⟩
theorem measure (H:ℕ) (r:W) (c:C):
    load (fun e:New L H×Bool=>newLeft w L ev H e.1 e.2) (fun e=>newCol L H e.1) r c=
      load (fun e:New L H×Bool=>newRow L ev H e.1 e.2) (fun e=>newCol L H e.1) r c:=by
  apply Fintype.card_congr (Equiv.subtypeEquiv (permutation w L ev H) ?_);intro z
  dsimp only
  rw [(location w L ev H z).1,(location w L ev H z).2]
theorem balanced (H:ℕ) (even:Even H) (room:∀r c,adjust (L r c)≤H) (r:W) (c:C):
    L r c+load (fun e:New L H×Bool=>newLeft w L ev H e.1 e.2) (fun e=>newCol L H e.1) r c=H:=by
  rw [measure];exact filled L ev even room r c

def freshOrder (w:Order W) (c:Order C) (L:W→C→ℕ) (H:ℕ):Order (New L H):=
  (c.sig (fun j=>Order.fin (Fintype.card (OddRows L j)/2))).sum
    (c.sig (fun j=>w.sig (fun i=>Order.fin (halfFill H (L i j)))))

end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.balanced
