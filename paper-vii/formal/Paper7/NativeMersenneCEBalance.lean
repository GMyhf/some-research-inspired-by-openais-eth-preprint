import Paper7.NativeMersenneCEMarginal

/-! Sequential minimum-load choices keep bucket populations within one
of each other. An integral average then forces every bucket to have
that exact population, independently of how the minimum is tied. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem congr_tally (t:ℕ) {p q:Fin E→Prop} (same:∀i,p i↔q i):tallyAt t p=tallyAt t q:=by
  unfold tallyAt;apply Finset.sum_congr rfl;intro i _;rw [propext (same i)]

theorem tally_step (j:Fin E) (p:Fin E→Prop):
    tallyAt (j.val+1) p=tallyAt j.val p+(if p j then 1 else 0):=by
  classical
  let ans:=if p j then 1 else 0
  have each (i:Fin E):
      (if i.val<j.val+1 ∧ p i then 1 else 0)=(if i.val<j.val ∧ p i then 1 else 0)+(if i=j then ans else 0):=by
    by_cases same:i=j
    · subst i;by_cases h:p j <;>simp [h,ans]
    · have h:i.val≠j.val:=fun e=>same (Fin.ext e)
      have lt:i.val<j.val+1 ↔ i.val<j.val:=by omega
      simp only [lt,if_neg same,add_zero]
  unfold tallyAt;simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

def boxes {X Y:Type} (bin:Fin E→X) (mark_:Fin E→Y) (t:ℕ) (b:X) (m:Y):ℕ:=
  tallyAt t (fun i=>bin i=b ∧ mark_ i=m)

theorem balanced {X Y:Type} (bin:Fin E→X) (mark_:Fin E→Y)
    (least:∀(j:Fin E) m,boxes bin mark_ j.val (bin j) (mark_ j)≤boxes bin mark_ j.val (bin j) m)
    (t:ℕ) (ht:t≤E) (b:X) (m n:Y):boxes bin mark_ t b m≤boxes bin mark_ t b n+1:=by
  induction t generalizing b m n with
  | zero=>simp [boxes,tallyAt]
  | succ t ih=>
    let j:Fin E:=⟨t,by omega⟩
    have step (u:Y):boxes bin mark_ (t+1) b u=boxes bin mark_ t b u+(if bin j=b ∧ mark_ j=u then 1 else 0):=by
      have h:=tally_step j (fun i=>bin i=b ∧ mark_ i=u)
      by_cases yes:bin j=b ∧ mark_ j=u
      · simpa only [boxes,if_pos yes] using h
      · simpa only [boxes,if_neg yes] using h
    rw [step,step]
    have old:=ih (by omega) b m n
    by_cases used:bin j=b ∧ mark_ j=m
    · obtain ⟨rfl,rfl⟩:=used
      have min_:=least j n
      change boxes bin mark_ t _ _≤boxes bin mark_ t _ _ at min_
      rw [if_pos ⟨rfl,rfl⟩];split <;>omega
    · rw [if_neg used];split <;>omega

theorem equal_average {Y:Type} [Fintype Y] (f:Y→ℕ) (n:ℕ)
    (bounded:∀u v,f u≤f v+1) (mass:(∑u,f u)=Fintype.card Y*n) (i:Y):f i=n:=by
  classical
  have total_:(∑_u:Y,n)=∑u,f u:=by rw [mass];simp
  rcases lt_trichotomy (f i) n with low|h|high
  · have all_:∀u,f u≤n:=fun u=>by have:=bounded u i;omega
    have strict:(∑u,f u)<∑_u:Y,n:=Finset.sum_lt_sum (fun u _=>all_ u) ⟨i,Finset.mem_univ _,low⟩
    omega
  · exact h
  · have all_:∀u,n≤f u:=fun u=>by have:=bounded i u;omega
    have strict:(∑_u:Y,n)<∑u,f u:=Finset.sum_lt_sum (fun u _=>all_ u) ⟨i,Finset.mem_univ _,high⟩
    omega

theorem mass {Y:Type} [Fintype Y] (t:ℕ) (p:Fin E→Prop) (f:Fin E→Y):
    (∑m:Y,tallyAt t (fun i=>p i ∧ f i=m))=tallyAt t p:=by
  classical
  unfold tallyAt;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  by_cases h:i.val<t ∧ p i
  · simp only [h.1,h.2,true_and,if_true,Finset.sum_ite_eq,Finset.mem_univ]
  · have none_ (m:Y):¬(i.val<t ∧ p i ∧ f i=m):=fun z=>h ⟨z.1,z.2.1⟩
    simp only [if_neg (none_ _),if_neg h,Finset.sum_const_zero]

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.balanced
#print axioms Paper7.NativeMersenne.GraphFirst.equal_average
