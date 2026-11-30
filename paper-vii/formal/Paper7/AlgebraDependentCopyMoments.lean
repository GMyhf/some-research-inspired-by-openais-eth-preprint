import Paper7.AlgebraSourceSampling
import Paper7.MainConditional
import Paper7.AlgebraSourceFourMoments

/-! Exact product moments when each eligible arc has its own nonempty
set of unread copies. Every coordinate is uniform on its actual fibre. -/
namespace Paper7.DependentCopies
open Finset MainAverage MainConditional
open scoped Classical BigOperators
variable {E : Type} [Fintype E] [DecidableEq E]
  (A : E → Type) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]

def key (e : E) : Lens ((i:E)→A i) (A e) where
  get x := x e
  put x a := Function.update x e a
  get_put := by intros;simp
  put_get := by intros;simp
  put_put := by intros;simp

theorem coordinate (e : E) (f : A e → ℚ) :
    mean (fun x : (i:E)→A i=>f (x e))=mean f := by
  have h := mean_refresh (key A e) (fun x : (i:E)→A i=>f (x e))
  simpa only [key,Function.update_self,mean_const] using h.symm

theorem pair (e j : E) (different : e≠j) (f : A e → ℚ) (g : A j → ℚ) :
    mean (fun x : (i:E)→A i=>f (x e)*g (x j))=mean f*mean g := by
  have h := mean_refresh (key A e) (fun x : (i:E)→A i=>f (x e)*g (x j))
  simp only [key,Function.update_self,Function.update_of_ne different.symm,
    AnalysisSplit.mean_scale,coordinate] at h
  rw [show (fun a : A e=>f a*mean g)=(fun a=>mean g*f a) by funext a;ring,
    AnalysisSplit.mean_scale,mul_comm] at h
  exact h.symm

theorem variance (f : (e:E)→A e→ℚ) :
    mean (fun x : (e:E)→A e=>(∑ e, (f e (x e)-mean (f e)))^2) =
      ∑ e,mean (fun a:A e=>(f e a-mean (f e))^2) := by
  let u (e:E) (a:A e) := f e a-mean (f e)
  have zero (e:E) : mean (u e)=0 := by
    change mean (fun a:A e=>f e a-mean (f e))=0
    rw [mean_sub,mean_const,sub_self]
  have cross (e j:E) (ne:e≠j) : mean (fun x : (i:E)→A i=>u e (x e)*u j (x j))=0 := by
    rw [pair A e j ne,zero,zero_mul]
  change mean (fun x : (i:E)→A i=>(∑e,u e (x e))^2)=∑e,mean (fun a:A e=>(u e a)^2)
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [mean_sum]
  apply sum_congr rfl
  intro e _
  rw [mean_sum]
  calc
    _=mean (fun x : (i:E)→A i=>u e (x e)*u e (x e)) := by
      apply sum_eq_single e
      · intro j _ ne
        exact cross e j (Ne.symm ne)
      · simp
    _=mean (fun a:A e=>u e a*u e a) := coordinate A e (fun a=>u e a*u e a)

theorem bernoulli (f : (e:E)→A e→Bool) :
    mean (fun x : (e:E)→A e=>(∑ e, ((f e (x e)).toNat-mean (fun a:A e=>((f e a).toNat:ℚ))))^2)
      ≤(Fintype.card E:ℚ)/4 := by
  rw [variance A (fun e a=>((f e a).toNat:ℚ))]
  calc
    _≤∑ _e:E,(1/4:ℚ) := sum_le_sum (fun e _=>SourceSampling.bernoulli_variance (f e))
    _=_ := by simp;ring

#print axioms coordinate
#print axioms pair
#print axioms variance
#print axioms bernoulli
end Paper7.DependentCopies
