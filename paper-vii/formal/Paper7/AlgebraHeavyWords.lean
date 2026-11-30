import Paper7.AlgebraSourceUnions

/-! Full-word marginals, their translation orbits, and genuine
repeated arc permissions in each of two separated dense word classes. -/

namespace Paper7.HeavyWords
open Finset CopyCuts
open scoped Classical BigOperators
variable {u:ℕ} {A:Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
abbrev Word (u:ℕ) (A:Type):=Fin (u+1)→A
def offset (w:Word u A) (i:Fin u):=w i.succ-w 0

omit [Fintype A] [DecidableEq A] in
theorem separated {w z:Word u A} (h:offset w=offset z) (ne:w≠z) : ∀i,w i≠z i:=by
  have diff (i:Fin u):w i.succ-w 0=z i.succ-z 0:=congrFun h i
  have atZero:w 0≠z 0:=by
    intro eq;apply ne;funext i;refine Fin.cases eq (fun j=>?_) i
    have p:=diff j;rw [eq] at p;exact sub_left_inj.mp p
  intro i
  refine Fin.cases atZero (fun j eq=>?_) i
  have p:=diff j;rw [eq] at p;exact atZero (sub_right_inj.mp p)

theorem dense (mass:Word u A→ℕ) (P C:ℕ) (pos:0<P) (tot:∑w,mass w=P)
    (cap:∀w,Fintype.card A^(u+1)*mass w≤C*P)
    (room:4*C<3*Fintype.card A) :
    ∃w z:Word u A,(∀i,w i≠z i) ∧ P≤4*Fintype.card A^(u+1)*mass w ∧ P≤4*Fintype.card A^(u+1)*mass z:=by
  classical
  let r:=Fintype.card A
  let S:=r^(u+1)
  let H:=univ.filter (fun w:Word u A=>P≤4*S*mass w)
  have cardW:Fintype.card (Word u A)=S:=by simp [Word,S,r]
  have hmem (w:Word u A):w∈H↔P≤4*S*mass w:=by simp [H]
  by_contra none
  have unique:Function.Injective (fun w:↥H=>offset w.val):=by
    intro w z same
    by_contra ne
    have neq:w.val≠z.val:=fun eq=>ne (Subtype.ext eq)
    exact none ⟨w.val,z.val,separated same neq,(hmem _).mp w.property,(hmem _).mp z.property⟩
  have sz:H.card≤r^u:=by
    have sz:=Fintype.card_le_of_injective _ unique
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,r] using sz
  have each(w:Word u A):4*S*mass w≤P+(if w∈H then 4*C*P else 0):=by
    by_cases yes:w∈H
    · rw [if_pos yes];have h:S*mass w≤C*P:=cap w;nlinarith only [h]
    · rw [if_neg yes];have :=(hmem w).not.mp yes;omega
  have L:(∑w:Word u A,4*S*mass w)=4*S*P:=by rw [←mul_sum,tot]
  have R:(∑w:Word u A,(P+(if w∈H then 4*C*P else 0)))=S*P+H.card*(4*C*P):=by
    rw [sum_add_distrib,←sum_filter];simp [cardW]
  have h:=sum_le_sum (s:=univ) fun w _=>each w
  rw [L,R] at h
  have bd:=h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _)
  have eq:S=r^u*r:=pow_succ _ _
  rw [eq] at bd
  have le:(3*r)*(r^u*P)≤(4*C)*(r^u*P):=by nlinarith only [bd]
  have pr:0<r:=by dsimp [r];exact Fintype.card_pos
  have fact:0<r^u*P:=Nat.mul_pos (pow_pos pr _) pos
  exact (not_le.mpr room) (Nat.le_of_mul_le_mul_right le fact)

variable {E J:Type} [Fintype E] [Fintype J] [DecidableEq E]
noncomputable def arcSet (f:E×J→Word u A) (w:Word u A):Finset E:=univ.filter (fun e=>∃j,f (e,j)=w)

omit [AddCommGroup A] [Fintype A] [DecidableEq E] in
theorem mem_arcSet (f:E×J→Word u A) (w:Word u A) (e:E) : e∈arcSet f w ↔ ∃j,f (e,j)=w:=by simp [arcSet]

omit [AddCommGroup A] [Fintype A] [DecidableEq E] in
theorem occurrences (f:E×J→Word u A) (w:Word u A):
    SourceUnions.size f w≤(arcSet f w).card*Fintype.card J:=by
  classical
  let h:{p:E×J // f p=w} ↪ ↥(arcSet f w)×J:=
    {toFun:=fun p=>(⟨p.val.1,mem_filter.mpr ⟨mem_univ _,p.val.2,p.property⟩⟩,p.val.2)
     inj':=fun x y e=>Subtype.ext (Prod.ext (congrArg (fun z:↥(arcSet f w)×J=>z.1.val) e) (congrArg (fun z:↥(arcSet f w)×J=>z.2) e))}
  simpa only [Fintype.card_prod,Fintype.card_coe,SourceUnions.size] using Fintype.card_le_of_embedding h

omit [DecidableEq E] in
theorem heavy_arcs [Nonempty E] [Nonempty J] (f:E×J→Word u A) (C:ℕ)
    (cap:∀w,Fintype.card A^(u+1)*SourceUnions.size f w≤C*Fintype.card (E×J))
    (room:4*C<3*Fintype.card A) :
    ∃w z:Word u A,(∀i,w i≠z i) ∧ Fintype.card E≤4*Fintype.card A^(u+1)*(arcSet f w).card ∧
      Fintype.card E≤4*Fintype.card A^(u+1)*(arcSet f z).card:=by
  have total:(∑w,SourceUnions.size f w)=Fintype.card (E×J):=by
    rw [←SourceUnions.joint f univ];simp
  obtain ⟨w,z,sep,hw,hz⟩:=dense (SourceUnions.size f) _ C Fintype.card_pos total cap room
  let S:=4*Fintype.card A^(u+1)
  have bounds (x:Word u A) (hh:Fintype.card (E×J)≤S*SourceUnions.size f x):Fintype.card E≤S*(arcSet f x).card:=by
    have h:=hh.trans (Nat.mul_le_mul_left S (occurrences f x))
    rw [Fintype.card_prod,←Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  exact ⟨w,z,sep,bounds w hw,bounds z hz⟩

#print axioms separated
#print axioms dense
#print axioms mem_arcSet
#print axioms occurrences
#print axioms heavy_arcs
end Paper7.HeavyWords
