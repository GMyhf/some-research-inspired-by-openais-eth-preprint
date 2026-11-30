import Paper7.FourCloneMomentOriginalIncidence
import Paper7.FourCloneMomentRouting

/-! Evaluate the genuine two-port equality table, including its two
Boolean arguments and both physical retained wires. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork PermissionUniversalVertex PermissionUniversalSoft
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool)
abbrev N:=network G regular R σ
def leg (p:Literal G) : Bool ≃ Edge (N:=network G regular R σ) p where
  toFun b:=⟨(p,b),rfl⟩
  invFun e:=e.val.2
  left_inv _:=rfl
  right_inv e:=Subtype.ext (Prod.ext e.property.symm rfl)
def bitsPair:(Bool×Bool)≃(Bool→Bool) where
  toFun z b:=if b then z.2 else z.1
  invFun f:=(f false,f true)
  left_inv _:=rfl
  right_inv f:=funext (fun b=>by cases b <;> rfl)
def rowChart (p:Literal G):(Bool×Bool)≃(Edge (N:=network G regular R σ) p→Bool):=
  bitsPair.trans ((leg G regular σ p).arrowCongr (Equiv.refl _))
theorem rowTable (p:Literal G) (c:R) (read:Edge (N:=network G regular R σ) p→Bool)
    (once:read (leg G regular σ p false)=false ∨ read (leg G regular σ p true)=false):
    table (N:=network G regular R σ) p c read=∏e:Edge (N:=network G regular R σ) p,Routing.unary c (read e):=by
  classical
  rw [table,←(rowChart G regular σ p).sum_comp,Fintype.sum_prod_type,←(leg G regular σ p).prod_comp]
  let v:=leg (R:=R) G regular σ p
  have old (b z:Bool):(network G regular R σ).lval p (extend p (rowChart G regular σ p (b,z)))=numeral (decide (b=z)):=by
    change numeral (R:=R) (decide (extend (N:=network G regular R σ) p (rowChart G regular σ p (b,z)) (p,false)=extend (N:=network G regular R σ) p (rowChart G regular σ p (b,z)) (p,true)))=_
    simp only [extend,dif_pos (show (network G regular R σ).left (p,false)=p from rfl),dif_pos (show (network G regular R σ).left (p,true)=p from rfl)];rfl
  have factors(b z:Bool):(∏e:Edge (N:=network G regular R σ) p,kernel c (rowChart G regular σ p (b,z) e) (read e))=
      kernel c z (read (v true))*kernel c b (read (v false)):=by
    rw [←v.prod_comp,Fintype.prod_bool];rfl
  simp_rw [old,factors];rw [Fintype.prod_bool,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  change _=Routing.unary c (read (v true))*Routing.unary c (read (v false))
  change read (v false)=false ∨ read (v true)=false at once
  cases h:read (v true) <;>cases j:read (v false) <;>simp_all [kernel,numeral,Routing.unary]
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.rowTable
