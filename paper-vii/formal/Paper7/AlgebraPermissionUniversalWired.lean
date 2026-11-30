import Paper7.AlgebraPermissionUniversalChain

/-! The ordinary equality rows constrain the two actual adjacent segment
ends. Their satisfying port assignments are in bijection with the two
endpoint spins and one spin per internal equality vertex. -/
namespace Paper7.PermissionUniversalWired
open Finset PermissionUniversalChain
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
abbrev Links (n:ℕ):=Fin (n+1)×Bool→Bool
def Stitched (z:Links n):Prop:=∀i:Fin n,z (i.castSucc,true)=z (i.succ,false)
def line (x y:Bool) (s:Fin n→Bool):Links n:=fun q=>if q.2 then Fin.snoc (α:=fun _:Fin (n+1)=>Bool) s y q.1
  else Fin.cons (α:=fun _:Fin (n+1)=>Bool) x s q.1

def fit (n:ℕ):((Bool×Bool)×(Fin n→Bool))≃{z:Links n // Stitched z} where
  toFun q:=⟨line q.1.1 q.1.2 q.2,by intro i;simp [line]⟩
  invFun z:=((z.val (0,false),z.val (Fin.last n,true)),fun i=>z.val (i.castSucc,true))
  left_inv q:=by rcases q with ⟨⟨x,y⟩,s⟩;simp [line]
  right_inv z:=by
    apply Subtype.ext;funext q;rcases q with ⟨i,s⟩;cases s
    · refine Fin.cases ?_ (fun j=>?_) i
      · simp [line]
      · simp only [line,Bool.false_eq_true,if_false,Fin.cons_succ];exact z.property j
    · refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [line]

variable {R:Type} [CommRing R]
theorem contract (Q:Matrix Bool Bool R) (n:ℕ) (b:Bool×Bool→R):
    (∑z:Links n,if Stitched z then b (z (0,false),z (Fin.last n,true))*
      ∏j:Fin (n+1),Q (z (j,false)) (z (j,true)) else 0)=
      ∑u:Bool×Bool,b u*(Q^(n+1)) u.1 u.2:=by
  rw [←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ,←(fit n).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro u _
  rw [←transfer Q n u.1 u.2,mul_sum]
  apply sum_congr rfl;intro s _
  simp only [fit,Equiv.coe_fn_mk,line,Bool.false_eq_true,if_false,if_true,Fin.cons_zero,Fin.snoc_last,Prod.mk.eta]
  rw [segments]

#print axioms fit
#print axioms contract
end Paper7.PermissionUniversalWired
