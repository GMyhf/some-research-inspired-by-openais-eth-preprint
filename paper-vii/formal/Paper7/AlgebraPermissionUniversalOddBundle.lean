import Paper7.AlgebraPermissionUniversalChain

/-! Each genuine three-clause auxiliary component uses four clause
ports. Their routing supplies two matrix edges and gives exactly 19.
Independent copies contribute 19 to the appropriate actual power. -/
namespace Paper7.PermissionUniversalOddBundle
open Finset PermissionUniversalAux PermissionUniversalChain PermissionUniversalPath
open scoped BigOperators Classical
abbrev Quad:=(Bool×Bool)×(Bool×Bool)
def weight (x:Quad):ℤ:=pin x.1.1*mat x.1.1 x.1.2*binary x.1.2 x.2.1*mat x.2.1 x.2.2*pin x.2.2

theorem one:(∑z:Quad,weight z)=19:=by
  simp only [Fintype.sum_prod_type,weight]
  exact odd_value

abbrev Spare (c:ℕ):=Fin (2*c)×Bool→Bool
def load (c:ℕ) (z:Spare c) (j:Fin c):Quad:=
  ((z (pair c (j,false),false),z (pair c (j,false),true)),
   (z (pair c (j,true),false),z (pair c (j,true),true)))

def spins (c:ℕ):Spare c≃(Fin c→Quad) where
  toFun:=load c
  invFun z q:=let i:=(pair c).symm q.1
    if i.2 then (if q.2 then (z i.1).2.2 else (z i.1).2.1)
    else (if q.2 then (z i.1).1.2 else (z i.1).1.1)
  left_inv z:=by
    funext q;rcases q with ⟨i,b⟩;obtain ⟨⟨j,a⟩,rfl⟩:=(pair c).surjective i
    cases a <;> cases b <;> simp [load]
  right_inv z:=by funext j;simp [load]

def clauses (c:ℕ) (z:Spare c):ℤ:=∏j:Fin c,pin (load c z j).1.1*binary (load c z j).1.2 (load c z j).2.1*pin (load c z j).2.2
def edges (c:ℕ) (z:Spare c):ℤ:=∏i:Fin (2*c),mat (z (i,false)) (z (i,true))

theorem weights (c:ℕ) (z:Spare c):clauses c z*edges c z=∏j:Fin c,weight ((spins c z) j):=by
  unfold edges;rw [←(pair c).prod_comp (fun i=>mat (z (i,false)) (z (i,true))),Fintype.prod_prod_type]
  unfold clauses;rw [←prod_mul_distrib];apply prod_congr rfl;intro j _
  rw [Fintype.prod_bool];dsimp only [weight,load,spins,Equiv.coe_fn_mk];ring

theorem exact (c:ℕ):(∑z:Spare c,clauses c z*edges c z)=19^c:=by
  simp_rw [weights]
  let f (z:Fin c→Quad):ℤ:=∏j,weight (z j)
  change (∑z:Spare c,f (spins c z))=_
  rw [(spins c).sum_comp f]
  change (∑z:Fin c→Quad,∏j,weight (z j))=_
  rw [←Fintype.prod_sum (fun _:Fin c=>weight)]
  simp [one]

#print axioms weights
#print axioms exact
end Paper7.PermissionUniversalOddBundle
