import Paper7.AlgebraBalancedSlots
import Paper7.AlgebraExactCompletion
import Paper7.AlgebraCopyCuts
import Paper7.HamiltonianPolynomial

/-! The squarefree monomials of the printed loopless Hamiltonian
polynomial are indexed once by the actual spanning permutations. -/
namespace Paper7.PermissionCycleMonomials
open Finset MvPolynomial CycleCompletion CopyCuts BalancedFactors
open scoped Classical BigOperators
noncomputable section
variable {N:ℕ}(big:2≤N)
abbrev Tour (N:ℕ):=Spanning (Fin N)
abbrev Mon (N:ℕ):=Edge N→₀ℕ
def arc (f:Tour N):Fin N↪Edge N where
  toFun v:=⟨(v,f.val v),by
    letI : Nontrivial (Fin N):=Fintype.one_lt_card_iff_nontrivial.mp (by simpa using big)
    exact decide_eq_true (f.property.apply_ne Set.nontrivial_univ (Set.mem_univ v)).symm⟩
  inj' v w eq:=congrArg (fun e:Edge N=>e.val.1) eq
def arcs (f:Tour N):Finset (Edge N):=univ.map (arc big f)
theorem includes (f:Tour N)(e:Edge N):e∈arcs big f ↔ f.val e.val.1=e.val.2:=by
  constructor
  · intro h;obtain ⟨v,_,eq⟩:=mem_map.mp h;subst e;rfl
  · intro h;exact mem_map.mpr ⟨e.val.1,mem_univ _,Subtype.ext (Prod.ext rfl h)⟩
def expo (f:Tour N):Mon N:=indicator (arcs big f)
def family:Finset (Mon N):=univ.image (expo big)
theorem at_ (f:Tour N)(e:Edge N):expo big f e=if f.val e.val.1=e.val.2 then 1 else 0:=by
  simp only [expo,indicator_apply,includes]
theorem injective:Function.Injective (expo big):=by
  intro f g eq;apply Subtype.ext;apply Equiv.ext;intro v
  have ev:=DFunLike.congr_fun eq (arc big f v)
  simp only [at_] at ev
  change (if f.val v=f.val v then (1:ℕ) else 0)=(if g.val v=f.val v then 1 else 0) at ev
  by_contra ne;simp [Ne.symm ne] at ev
theorem degree (f:Tour N):(expo big f).degree=N:=by simp [expo,indicator_degree,arcs]
theorem amount:(family big).card=(N-1).factorial:=by
  rw [family,card_image_of_injective _ (injective big),card_univ]
  have t:=count_spanning (X:=Fin N) (by simpa using (by omega:0<N))
  simpa only [Fintype.card_fin] using t
theorem member {m:Mon N}:m∈family big ↔ ∃f,expo big f=m:=by simp [family]
theorem sameDegree {m:Mon N}(good:m∈family big):m.degree=N:=by obtain ⟨f,rfl⟩:=(member big).mp good;exact degree big f

variable {K:Type}[CommRing K]
def formal: MvPolynomial (Edge N) K:=∑m∈family big,monomial m 1
theorem coefficient (m:Mon N):coeff m (formal big:MvPolynomial (Edge N) K)=if m∈family big then 1 else 0:=by
  simp [formal,coeff_sum,coeff_monomial,eq_comm]
theorem polynomial:
    (formal big:MvPolynomial (Edge N) K)=∑f:Tour N,∏v:Fin N,X (arc big f v):=by
  rw [formal,family,sum_image (fun _ _ _ _ eq=>injective big eq)]
  apply sum_congr rfl;intro f _
  rw [expo,BalancedFactors.indicator_sum]
  have eq:=monomial_sum_index (R:=K) (arcs big f) (fun x=>Finsupp.single x 1) (1:K)
  simpa only [C_1,one_mul,arcs,prod_map] using eq

def permitted:Tour N≃HamiltonianPolynomial.Supported (HCSwitch.loopless N) where
  toFun f:=⟨⟨f.val,fun v=>(arc big f v).property⟩,f.property⟩
  invFun f:=⟨f.val.val,f.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem original:
    (formal big:MvPolynomial (Edge N) K)=HamiltonianPolynomial.polynomial (HCSwitch.loopless N)
      (fun e=>if h:HCSwitch.loopless N e.1 e.2=true then X (⟨e,h⟩:Edge N) else 0):=by
  rw [polynomial,HamiltonianPolynomial.polynomial]
  apply Fintype.sum_equiv (permitted big);intro f
  apply prod_congr rfl;intro v _
  change X (arc big f v)=if h:HCSwitch.loopless N v (f.val v)=true then X (⟨(v,f.val v),h⟩:Edge N) else 0
  have ok:HCSwitch.loopless N v (f.val v)=true:=(arc big f v).property
  rw [dif_pos ok]
  rfl
#print axioms amount
#print axioms coefficient
#print axioms original
end
end Paper7.PermissionCycleMonomials
