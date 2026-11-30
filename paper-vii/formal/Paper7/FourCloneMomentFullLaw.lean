import Paper7.FourCloneMomentHeadLaw
import Paper7.FourCloneMomentOriginalIncidence

/-! The remaining coordinates of both endpoint words are uniformly
independent of the biased first-coordinate gadget. Ordered full-cell
probabilities therefore have their exact physical alphabet and role
multiplicities, including the selected nonpin implication family. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open Symbols MainAverage LocalLaw CNF SourceSeats
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {k:ℕ}
abbrev Tail (k:ℕ):=Fin k→S
def diceSplit:((Key G K→Tail k)×(Key G K→Head))≃(Key G K→Tape k) where
  toFun z j:=(z.1 j,z.2 j)
  invFun x:=(fun j=>(x j).1,fun j=>(x j).2)
  left_inv _:=rfl
  right_inv _:=rfl
def headOf (c:Cell (k+1) 64):S×S:=(c.1 0,c.2 0)
def tailsOf (c:Cell (k+1) 64):Tail k×Tail k:=(fun j=>c.1 j.succ,fun j=>c.2 j.succ)
theorem cell_iff (l r:S) (u v:Tail k) (c:Cell (k+1) 64):
    (Fin.cases l u,Fin.cases r v)=c ↔ (l,r)=headOf c ∧ (u,v)=tailsOf c:=by
  constructor
  · rintro rfl;exact ⟨rfl,by apply Prod.ext <;>funext j <;>rfl⟩
  · rintro ⟨head,tail⟩
    apply Prod.ext
    · funext j;refine Fin.cases (congrArg Prod.fst head) (fun i=>congrFun (congrArg Prod.fst tail) i) j
    · funext j;refine Fin.cases (congrArg Prod.snd head) (fun i=>congrFun (congrArg Prod.snd tail) i) j
theorem factor_mean {U T:Type} [Fintype U] [Nonempty U] [Fintype T] [Nonempty T] (p:U→ℚ) (r:T→ℚ):
    mean (fun z:U×T=>p z.1*r z.2)=mean p*mean r:=by
  rw [Dice.product_mean (fun u t=>p u*r t)];simp_rw [constant_multiple]
  unfold mean;rw [←Finset.sum_mul];ring
theorem tail_law (p:Literal G) (u:Column G) (w:Tail k×Tail k):
    mean (fun z:Key G K→Tail k=>indicator ((z (.inl (.inl p)),z (.inl (.inr u)))=w))=1/((64:ℚ)^k)^2:=by
  let a:=two (A:=Tail k) (Sum.inl (.inl p):Key G K) (.inl (.inr u)) (by intro h;cases h)
  calc _=mean (fun v:Tail k×Tail k=>indicator (v=w)):=lens a _
       _=_:=by simp [mean,indicator,pow_two]
theorem full_law (e:Wire G) (c:Cell (k+1) 64):
    Collision.law (wire G key regular) e c=(1/((64:ℚ)^k)^2)*mean (fun H:Key G K→Head=>indicator (headCell G key regular H e=headOf c)):=by
  let e_:=diceSplit (K:=K) (k:=k) G
  let T:=fun q:Key G K→Tail k=>indicator ((q (.inl (.inl e.1)),q (.inl (.inr (owner G regular e))))=tailsOf c)
  let H:=fun q:Key G K→Head=>indicator (headCell G key regular q e=headOf c)
  have point(q:(Key G K→Tail k)×(Key G K→Head)):indicator (wire G key regular (e_ q) e=c)=T q.1*H q.2:=by
    unfold indicator
    change (if (Fin.cases _ _,Fin.cases _ _)=c then _ else _) =_
    simp only [cell_iff]
    unfold T H indicator
    let a:=headCell G key regular q.2 e=headOf c
    let b:=(q.1 (.inl (.inl e.1)),q.1 (.inl (.inr (owner G regular e))))=tailsOf c
    change (if a ∧ b then (1:ℚ) else 0)=(if b then 1 else 0)*(if a then 1 else 0)
    split_ifs <;>simp_all
  unfold Collision.law;rw [←reindex e_ (fun q=>indicator (wire G key regular q e=c))]
  simp_rw [point];rw [factor_mean T H,tail_law]
theorem population (c:Cell (k+1) 64):
    ∑e:Wire G,Collision.law (wire G key regular) e c=(Fintype.card (Wire G):ℚ)/Fintype.card (Cell (k+1) 64):=by
  have pair(p:Literal G): (∑b:Bool,mean (fun H:Key G K→Head=>indicator (headCell G key regular H (p,b)=headOf c)))=2/64^2:=by
    rcases p with v|p
    · rw [Fintype.sum_bool];exact pin_pair G key regular v _
    · have zero:role G (.inl (Sum.inr p))=Kind.plain (.inl (Sum.inr p)):=by cases p <;>rfl
      simp only [Fintype.sum_bool,ordinary G key regular _ zero];norm_num
  simp only [full_law,Fintype.sum_prod_type,←Finset.mul_sum,pair,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ];field_simp;ring
theorem matching_population (c:Cell (k+1) 64):
    ∑u:V×Fin 4,Collision.law (fun q j=>wire G key regular q (selected G j)) u c=
      (Fintype.card (V×Fin 4):ℚ)/Fintype.card (Cell (k+1) 64):=by
  have each(u:V×Fin 4):Collision.law (fun q j=>wire G key regular q (selected G j)) u c=(1/((64:ℚ)^k)^2)*(1/64^2):=by
    change Collision.law (wire G key regular) (selected G u) c=_
    rw [full_law];exact congrArg (fun z:ℚ=>(1/((64:ℚ)^k)^2)*z) (ordinary G key regular _ rfl true _)
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ];field_simp;ring
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.population
#print axioms Paper7.FourCloneMoment.Label.matching_population
