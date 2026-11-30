import Paper7.FourCloneMomentCollision
import Paper7.FourCloneMomentDice
import Mathlib.Data.Fintype.Pi

/-! Exact factorization of the joint law when two printed wire labels
read disjoint sets of equally likely independent primitive codes.
The weights of individual wires may differ. -/
noncomputable section
namespace Paper7.FourCloneMoment.LocalLaw
open MainAverage
open scoped Classical BigOperators
variable {K A E C:Type} [Fintype K] [DecidableEq K] [Fintype A] [Inhabited A]
def Sees {Z:Type} (s:Finset K) (f:(K→A)→Z):Prop:=∀x y,(∀i∈s,x i=y i)→f x=f y
def glue (s:Finset K) (u:s→A) (v:{i:K//i∉s}→A) (j:K):A:=if h:j∈s then u ⟨j,h⟩ else v ⟨j,h⟩
def divide (s:Finset K):((s→A)×({i:K//i∉s}→A))≃(K→A) where
  toFun z:=glue s z.1 z.2
  invFun x:=(fun i=>x i.val,fun j=>x j.val)
  left_inv z:=by apply Prod.ext <;>funext i <;>simp [glue,i.property]
  right_inv x:=by funext i;by_cases h:i∈s <;>simp [glue,h]
theorem reindex {X Y:Type} [Fintype X] [Fintype Y] (e:X≃Y) (f:Y→ℚ):mean (fun x=>f (e x))=mean f:=by
  unfold mean;rw [e.sum_comp,Fintype.card_congr e]
theorem constant_multiple {X:Type} [Fintype X] (v:ℚ) (a:X→ℚ):mean (fun x=>v*a x)=v*mean a:=by
  unfold mean;rw [←Finset.mul_sum];ring
theorem independent (s t:Finset K) (dis:Disjoint s t) (f g:(K→A)→ℚ) (left:Sees s f) (right:Sees t g):
    mean (fun x=>f x*g x)=mean f*mean g:=by
  let F:=fun u:s→A=>f (glue s u (fun _=>default))
  let H:=fun v:{j:K//j∉s}→A=>g (glue s (fun _=>default) v)
  have a(u:s→A) (v:{j:K//j∉s}→A):f (divide s (u,v))=F u:=by
    apply left;intro i hi;simp [divide,glue,hi]
  have b(u:s→A) (v:{j:K//j∉s}→A):g (divide s (u,v))=H v:=by
    apply right;intro i hi;have out:i∉s:=fun yes=>Finset.disjoint_left.mp dis yes hi
    simp [divide,glue,out]
  rw [←reindex (divide s) f,←reindex (divide s) g,←reindex (divide s) (fun x=>f x*g x)]
  simp only [a,b]
  rw [Dice.product_mean (fun u v=>F u*H v),Dice.product_mean (fun u (_:{j:K//j∉s}→A)=>F u),Dice.product_mean (fun (_:s→A) v=>H v)]
  simp only [mean_const,constant_multiple]
  have factor:(fun u:s→A=>F u*mean H)=fun u=>(mean H)*F u:=funext (fun _=>mul_comm ..)
  rw [factor,constant_multiple,mul_comm]
variable [Fintype C] [DecidableEq C]
theorem wire_collision (color:(K→A)→E→C) (S:E→Finset K) (depends:∀e,Sees (S e) (fun x=>color x e))
    (e f:E) (dis:Disjoint (S e) (S f)):
    mean (fun w=>indicator (color w e=color w f))=Collision.overlap color e f:=by
  have point (x:K→A):indicator (color x e=color x f)=∑c,indicator (color x e=c)*indicator (color x f=c):=by
    rw [Finset.sum_eq_single (color x e)]
    · simp [indicator,eq_comm]
    · intro c _ no;simp [indicator,Ne.symm no]
    · simp
  simp_rw [point];rw [mean_sum];apply Finset.sum_congr rfl;intro c _
  apply independent (S e) (S f) dis
  · intro x y he;exact congrArg (fun z=>indicator (z=c)) (depends e x y he)
  · intro x y he;exact congrArg (fun z=>indicator (z=c)) (depends f x y he)
end Paper7.FourCloneMoment.LocalLaw
#print axioms Paper7.FourCloneMoment.LocalLaw.independent
#print axioms Paper7.FourCloneMoment.LocalLaw.wire_collision
