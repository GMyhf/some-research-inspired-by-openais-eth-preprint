import Paper7.AlgebraPermissionClauseSubdivision

/-! The exact incidence multiset of the real generated rows. Every
old occurrence keeps its original variable once and each private
variable occurs precisely twice, including the endpoint of the path. -/
namespace Paper7.PermissionClauseDegrees
open Finset DefinitionalCNF CNFCloning PermissionUniversalIndexedCNF PermissionClauseSubdivision
open scoped Classical BigOperators
variable {V:Type} (F:CNF V)

theorem charges {n:ℕ} (l:Fin n→Fin 3) (d:Var F n→ℕ):
    (∑q:Position (actual F l),d (owner (actual F l) q))=
    ∑e:Position F,(d (.inl (owner F e))+2*∑j:Fin n,d (.inr (e,j))):=by
  classical
  let cl:=clauseList F l
  have rewrite_port (p:Occ cl):d (owner (actual F l) (ports cl p))=d (cl p.1)[p.2].1:=by
    change d ((file cl)[(ports cl p).1][(ports cl p).2]).1=_
    rw [at_port]
  have bridge:(∑q:Position (actual F l),d (owner (actual F l) q))=∑p:Occ cl,d (owner (actual F l) (ports cl p)):=by
    convert ((ports cl).sum_comp (fun q=>d (owner (actual F l) q))).symm using 1
  rw [bridge]
  simp_rw [rewrite_port]
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  have old (c:Fin F.length):(∑j:Fin (cl (.inl c)).length,d (cl (.inl c))[j].1)=
      ∑j:Fin F[c].length,d (vertex F ⟨c,j⟩ (Fin.last n)):=by
    let eq:Fin F[c].length≃Fin (cl (.inl c)).length:=finCongr (by simp [cl,clauseList,renamed])
    rw [←eq.sum_comp];apply sum_congr rfl;intro j _;simp [eq,cl,clauseList,renamed]
  have new_ (p:Position F×Fin n):(∑j:Fin (cl (.inr p)).length,d (cl (.inr p))[j].1)=
      d (vertex F p.1 p.2.castSucc)+d (.inr p):=by
    change (∑j:Fin 2,d (cl (.inr p))[j].1)=_;rw [Fin.sum_univ_two];rfl
  simp_rw [old,new_]
  rw [←Fintype.sum_sigma (f:=fun q:Position F=>d (vertex F q (Fin.last n))),Fintype.sum_prod_type,←sum_add_distrib]
  apply sum_congr rfl;intro e _
  rw [sum_add_distrib]
  have all_:(∑j:Fin n,d (vertex F e j.castSucc))+d (vertex F e (Fin.last n))=
      d (.inl (owner F e))+∑j:Fin n,d (.inr (e,j)):=by
    rw [←Fin.sum_univ_castSucc (fun j=>d (vertex F e j)),Fin.sum_univ_succ];simp [vertex]
  change d (vertex F e (Fin.last n))+((∑j:Fin n,d (vertex F e j.castSucc))+∑j:Fin n,d (.inr (e,j)))=_
  omega

theorem occurrence {n:ℕ} (l:Fin n→Fin 3) (v:V):
    Fintype.card (Fiber (actual F l) (.inl v))=Fintype.card (Fiber F v):=by
  classical
  simp only [Fiber,Fintype.card_subtype,Finset.card_filter]
  rw [charges F l (fun x=>if x=Sum.inl v then 1 else 0)]
  simp

theorem fresh {n:ℕ} (l:Fin n→Fin 3) (e:Position F) (j:Fin n):
    Fintype.card (Fiber (actual F l) (.inr (e,j)))=2:=by
  classical
  simp only [Fiber,Fintype.card_subtype,Finset.card_filter]
  rw [charges F l (fun x=>if x=Sum.inr (e,j) then 1 else 0)]
  simp only [Sum.inl_ne_inr,if_false,zero_add,Sum.inr.injEq,Prod.mk.injEq]
  rw [sum_eq_single e]
  · simp
  · intro a _ ne;simp [ne]
  · simp

theorem ports {n:ℕ} (l:Fin n→Fin 3):
    Fintype.card (Position (actual F l))=(2*n+1)*Fintype.card (Position F):=by
  have h:=charges F l (fun _=>1)
  simpa [mul_comm,add_comm] using h

#print axioms charges
#print axioms fresh
#print axioms occurrence
#print axioms ports
end Paper7.PermissionClauseDegrees
