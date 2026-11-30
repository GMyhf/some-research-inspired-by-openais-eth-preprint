import Paper7.FourCloneMomentLocalLaw

/-! Public random coordinates can be moved exactly to a separate
finite factor, including any two distinct primitive words. This
computes the one-wire laws directly from the graph-only sampling
rule. -/
noncomputable section
namespace Paper7.FourCloneMoment.LocalLaw
open MainAverage
open scoped Classical BigOperators
variable {Ω K A:Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Inhabited A] [DecidableEq A]
theorem lens (l:Lens Ω A) (f:A→ℚ):mean (fun x:Ω=>f (l.get x))=mean f:=by
  let e:=l.separate (fun _=>default) (fun _ _=>rfl)
  let Rest:={x:Ω//l.get x=(default:A)}
  letI:Nonempty Rest:=⟨⟨l.put (Classical.choice (inferInstance:Nonempty Ω)) default,l.get_put ..⟩⟩
  have read(a:A) (z:Rest):l.get (e.symm (a,z))=a:=l.get_put _ _
  rw [←reindex e.symm (fun x:Ω=>f (l.get x)),Dice.product_mean (fun a (v:Rest)=>f (l.get (e.symm (a,v))))]
  simp_rw [read,mean_const]
variable [DecidableEq K]
def two (u v:K) (different:u≠v):Lens (K→A) (A×A) where
  get x:=(x u,x v)
  put x z:=Function.update (Function.update x u z.1) v z.2
  get_put _ _:=by simp [Function.update_of_ne,different]
  put_get _:=by simp
  put_put x z t:=by
    funext k
    unfold Function.update;split_ifs <;>rfl
end Paper7.FourCloneMoment.LocalLaw
#print axioms Paper7.FourCloneMoment.LocalLaw.lens
#print axioms Paper7.FourCloneMoment.LocalLaw.two
