import Paper7.WilliamsIKWCurves

noncomputable section
namespace Paper7.WilliamsIKW.Sampling
open scoped BigOperators
open Finset
def mean {A:Type} [Fintype A] (f:A→ℝ):ℝ:=(∑a,f a)/(Fintype.card A:ℝ)
theorem equiv {A B:Type} [Fintype A] [Fintype B] (e:A≃B) (f:B→ℝ):mean (fun a=>f (e a))=mean f:=by
  unfold mean;rw [e.sum_comp,Fintype.card_congr e]
theorem const {A:Type} [Fintype A] [Nonempty A] (c:ℝ):mean (fun _:A=>c)=c:=by
  unfold mean;simp [Fintype.card_ne_zero,Finset.sum_const,nsmul_eq_mul]
theorem add {A:Type} [Fintype A] (f g:A→ℝ):mean (fun a=>f a+g a)=mean f+mean g:=by
  unfold mean;rw [Finset.sum_add_distrib,add_div]
theorem sub {A:Type} [Fintype A] (f g:A→ℝ):mean (fun a=>f a-g a)=mean f-mean g:=by
  unfold mean;rw [Finset.sum_sub_distrib,sub_div]
theorem scale {A:Type} [Fintype A] (c:ℝ) (f:A→ℝ):mean (fun a=>c*f a)=c*mean f:=by
  unfold mean;rw [←Finset.mul_sum,mul_div_assoc]
theorem sum {A I:Type} [Fintype A] [Fintype I] (f:I→A→ℝ):
    mean (fun a=>∑i,f i a)=∑i,mean (f i):=by
  unfold mean;rw [Finset.sum_comm,Finset.sum_div]
theorem le {A:Type} [Fintype A] (f g:A→ℝ) (point:∀a,f a≤g a):mean f≤mean g:=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _=>point a)) (Nat.cast_nonneg _)
theorem independent {A B:Type} [Fintype A] [Fintype B] (f:A→ℝ) (g:B→ℝ):
    mean (fun z:A×B=>f z.1*g z.2)=mean f*mean g:=by
  unfold mean;rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro a _;rw [Finset.mul_sum]
def mark (p:Prop):ℝ:=if @decide p (Classical.propDecidable p) then 1 else 0
theorem mark_true {p:Prop} (h:p):mark p=1:=by simp [mark,h]
theorem mark_false {p:Prop} (h:¬p):mark p=0:=by simp [mark,h]
theorem binary (p:Prop):mark p*mark p=mark p:=by by_cases h:p <;>simp [mark,h]
theorem nonneg (p:Prop):0≤mark p:=by by_cases h:p <;>simp [mark,h]
theorem unit (p:Prop):mark p≤1:=by by_cases h:p <;>simp [mark,h]
theorem single {F:Type} [Field F] [Fintype F] (x:Fin m→F) (f:(Fin m→F)→ℝ) (s:F) (hs:s≠0):
    mean (fun z:(Fin m→F)×(Fin m→F)=>f (Extension.curve x z.1 z.2 s))=mean f:=by
  let e:=Extension.single x s hs
  calc _=mean (fun z:(Fin m→F)×(Fin m→F)=>f z.1):=equiv e (fun z=>f z.1)
       _=mean f:=by simpa only [mul_one,const] using independent f (fun _:(Fin m→F)=>(1:ℝ))
theorem pair {F:Type} [Field F] [Fintype F] (x:Fin m→F) (f g:(Fin m→F)→ℝ) (s t:F) (hs:s≠0) (ht:t≠0) (ne:s≠t):
    mean (fun z:(Fin m→F)×(Fin m→F)=>f (Extension.curve x z.1 z.2 s)*g (Extension.curve x z.1 z.2 t))=mean f*mean g:=
  (equiv (Extension.evaluations x s t hs ht ne) (fun z=>f z.1*g z.2)).trans (independent f g)
end Paper7.WilliamsIKW.Sampling
#print axioms Paper7.WilliamsIKW.Sampling.pair
