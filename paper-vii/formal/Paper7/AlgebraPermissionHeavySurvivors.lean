import Paper7.AlgebraHeavyWords
import Paper7.AlgebraPermissionMenuWords
import Mathlib.Algebra.Group.Fin.Basic

/-! Two complete signatures in the actually surviving owner law. Their
unread physical copies have mass at least P/(20S) measured against the
original population. The alphabet is any finite nonempty set. -/
namespace Paper7.PermissionHeavySurvivors

open Finset SourceUnions HeavyWords
open scoped BigOperators Classical

variable {u:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]

noncomputable def code (w:Word u A) : Word u (Fin (Fintype.card A)) := fun i=>Fintype.equivFin A (w i)

theorem dense (mass:Word u A→ℕ) (P C H:ℕ) (pos:0<P) (survive:99*P≤100*H) (total:(∑w,mass w)=H)
    (cap:∀w,Fintype.card A^(u+1)*mass w≤C*P) (room:1000*C≤891*Fintype.card A) :
    ∃a b:Word u A,(∀i,a i≠b i) ∧ P≤20*Fintype.card A^(u+1)*mass a ∧ P≤20*Fintype.card A^(u+1)*mass b := by
  classical
  let r:=Fintype.card A
  let n:=r^(u+1)
  let F:=univ.filter (fun w:Word u A=>P≤20*n*mass w)
  have rp:0<r:=Fintype.card_pos
  letI : NeZero (Fintype.card A):=⟨rp.ne'⟩
  have cardW:Fintype.card (Word u A)=n:=by simp [Word,n,r]
  have mem (w:Word u A):w∈F ↔ P≤20*n*mass w:=by simp [F]
  by_contra bad
  have unique:Function.Injective (fun w:↥F=>offset (code w.val)):=by
    intro x y eq
    by_contra ne
    have neq:code x.val≠code y.val:=by
      intro h
      exact ne (Subtype.ext (funext (fun i=>(Fintype.equivFin A).injective (congrFun h i))))
    have sep:=HeavyWords.separated eq neq
    exact bad ⟨x.val,y.val,fun i h=>sep i (congrArg (Fintype.equivFin A) h),(mem _).mp x.property,(mem _).mp y.property⟩
  have nF:F.card≤r^u:=by
    have v:=Fintype.card_le_of_injective _ unique
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,r] using v
  have each (w:Word u A):20*n*mass w≤P+(if w∈F then 20*C*P else 0):=by
    by_cases within:w∈F
    · have h:n*mass w≤C*P:=cap w
      rw [if_pos within];nlinarith only [h,Nat.zero_le P]
    · rw [if_neg within];have h:=(mem w).not.mp within;omega
  have lhs:(∑w:Word u A,20*n*mass w)=20*n*H:=by rw [←mul_sum,total]
  have rhs:(∑w:Word u A,(P+if w∈F then 20*C*P else 0))=n*P+F.card*(20*C*P):=by
    rw [sum_add_distrib,←sum_filter];simp [cardW]
  have h:=sum_le_sum (s:=univ) (fun w _=>each w)
  rw [lhs,rhs] at h
  have bounds:=h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ nF) _)
  have M:=Nat.mul_le_mul_left (20*n) survive
  have id:n=r^u*r:=pow_succ _ _
  rw [id] at bounds M
  have impossible:1880*r*(r^u*P)≤2000*C*(r^u*P):=by nlinarith only [bounds,M]
  have low:=Nat.le_of_mul_le_mul_right impossible (Nat.mul_pos (pow_pos rp _) pos)
  change 1000*C≤891*r at room
  omega

variable {E J:Type} [Fintype E] [Fintype J] [Nonempty E] [Nonempty J]
  (S:Finset (E×J)) (label:E×J→Word u A)

noncomputable def pool (w:Word u A) := univ.filter (fun e:E=>∃j,(e,j)∈S ∧ label (e,j)=w)

omit [Fintype A] [Nonempty A] [Nonempty E] [Nonempty J] in
theorem mem_pool (w:Word u A) (e:E) : e∈pool S label w ↔ ∃j,(e,j)∈S ∧ label (e,j)=w := by simp [pool]

omit [Fintype A] [Nonempty A] [Nonempty E] [Nonempty J] in
theorem occurrences (w:Word u A) : size (fun x:S=>label x.val) w≤(pool S label w).card*Fintype.card J := by
  let f (x:{x:S // label x.val=w}) : ↥(pool S label w)×J :=
    (⟨x.val.val.1,mem_filter.mpr ⟨mem_univ _,x.val.val.2,x.val.property,x.property⟩⟩,x.val.val.2)
  have mono:Function.Injective f:=by
    intro x y same
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun z:↥(pool S label w)×J=>z.1.val) same) (congrArg (fun z:↥(pool S label w)×J=>z.2) same)))
  simpa only [Fintype.card_prod,Fintype.card_coe,size] using Fintype.card_le_of_injective f mono

theorem pools (C:ℕ) (mass:99*Fintype.card (E×J)≤100*S.card)
    (cap:∀w,Fintype.card A^(u+1)*size label w≤C*Fintype.card (E×J)) (room:1000*C≤891*Fintype.card A) :
    ∃a b:Word u A,(∀i,a i≠b i) ∧ Fintype.card E≤20*Fintype.card A^(u+1)*(pool S label a).card ∧
      Fintype.card E≤20*Fintype.card A^(u+1)*(pool S label b).card := by
  let f (p:S):=label p.val
  have all_:(∑w,size f w)=S.card:=by rw [←SourceUnions.joint f univ];simp
  have capped (w:Word u A) : Fintype.card A^(u+1)*size f w≤C*Fintype.card (E×J) :=
    (Nat.mul_le_mul_left _ (PermissionConditionalWords.fiber S label w)).trans (cap w)
  obtain ⟨a,b,apart,l,r⟩:=dense (size f) (Fintype.card (E×J)) C S.card Fintype.card_pos mass all_ capped room
  have enough (w:Word u A) (h:Fintype.card (E×J)≤20*Fintype.card A^(u+1)*size f w) :
      Fintype.card E≤20*Fintype.card A^(u+1)*(pool S label w).card := by
    have bnd:=h.trans (Nat.mul_le_mul_left _ (occurrences S label w))
    rw [Fintype.card_prod,←Nat.mul_assoc] at bnd
    exact Nat.le_of_mul_le_mul_right bnd Fintype.card_pos
  exact ⟨a,b,apart,enough a l,enough b r⟩

#print axioms dense
#print axioms occurrences
#print axioms pools
end Paper7.PermissionHeavySurvivors
