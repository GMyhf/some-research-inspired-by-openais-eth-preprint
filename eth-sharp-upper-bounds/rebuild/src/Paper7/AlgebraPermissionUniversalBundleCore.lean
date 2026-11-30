import Paper7.AlgebraPermissionUniversalBoundarySum
import Paper7.AlgebraPermissionUniversalSoft

/-! Assemble the realigned complete old-port matching over the old
core, preserving arbitrary interactions between different bundles.
The three ordinary auxiliary clauses are used once per private pair. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionUniversalBundleCore
open Finset PermissionUniversalBundleTensor PermissionUniversalBoundarySum PermissionUniversalAux
  PermissionUniversalPath PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E:Type} [Fintype E]

def matchAll (n:ℕ):((E×Target n)×Bool)≃((E×Inc n)×Bool) where
  toFun z:=let q:=matchPort n (z.1.2,z.2);((z.1.1,q.1),q.2)
  invFun z:=let q:=(matchPort n).symm (z.1.2,z.2);((z.1.1,q.1),q.2)
  left_inv z:=by rcases z with ⟨⟨e,u⟩,s⟩;simp
  right_inv z:=by rcases z with ⟨⟨e,u⟩,s⟩;simp

def spread (n:ℕ):(E→Wires n)≃((E×Target n)×Bool→Bool) where
  toFun z q:=z q.1.1 (q.1.2,q.2)
  invFun z e q:=z ((e,q.1),q.2)
  left_inv _:=rfl
  right_inv _:=rfl

def two:((E×Bool)→Bool)≃(E→Bool×Bool) where
  toFun z e:=(z (e,false),z (e,true))
  invFun x q:=if q.2 then (x q.1).2 else (x q.1).1
  left_inv z:=by funext q;rcases q with ⟨e,s⟩;cases s <;> rfl
  right_inv _:=rfl

noncomputable def augmented (W:Weights E ℤ) (c:ℕ):Weights (E×Inc (2*c)) ℤ:=fun z=>
  W (fun q=>z ((q.1,none),q.2))*∏e:E,oldRows c (fun q=>z ((e,q.1),q.2))

theorem soft_core (W:Weights E ℤ) (c:ℕ):
    soft (fun z=>augmented W c (z∘(matchAll (E:=E) (2*c)).symm)) mat=19^(c*Fintype.card E)*soft W (mat^(2*c+1)):=by
  classical
  let score (u:E→Bool×Bool):ℤ:=W (two.symm u)
  let n:=2*c
  let f (z:((E×Target n)×Bool)→Bool):ℤ:=augmented W c (z∘(matchAll n).symm)*
    ∏j:E×Target n,mat (z (j,false)) (z (j,true))
  have initial:soft (fun z=>augmented W c (z∘(matchAll (E:=E) (2*c)).symm)) mat=(∑z:((E×Target n)×Bool)→Bool,f z):=by
    unfold soft;apply sum_congr _ (fun _ _=>rfl);ext;simp
  rw [initial,←(spread n).sum_comp f]
  calc _=∑z:E→Wires (2*c),score (fun e=>boundary (2*c) (onOld (2*c) (z e)))*∏e,localValue c (z e):=by
         apply sum_congr rfl;intro z _
         unfold f augmented;rw [Fintype.prod_prod_type]
         simp only [localValue,prod_mul_distrib]
         have core:(fun q:E×Bool=>(spread n z∘(matchAll n).symm) ((q.1,none),q.2))=
             two.symm (fun e=>boundary (2*c) (onOld (2*c) (z e))):=by
           funext q;rcases q with ⟨e,s⟩;cases s <;> rfl
         rw [core];unfold score;rw [mul_assoc];rfl
       _=19^(c*Fintype.card E)*∑z:E→Bool×Bool,score z*∏e,(mat^(2*c+1)) (z e).1 (z e).2:=all_bundles c score
       _=_:=by
         congr 1
         unfold soft;rw [←(two (E:=E)).sum_comp]
         apply sum_congr rfl;intro z _
         change W (two.symm (two z))*_=_
         rw [Equiv.symm_apply_apply];rfl

#print axioms matchAll
#print axioms soft_core
end Paper7.PermissionUniversalBundleCore
