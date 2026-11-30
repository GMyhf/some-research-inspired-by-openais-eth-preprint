import Paper7.NativeMersenneCEPrefix

/-! For any trial word the part of the original collision score that
can change is a fixed positive multiple of its existing load. During
the right sweep this is the load within the current left-label class. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphLabels NativePhysicalSlots.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def tallyAt (t:ℕ) (p:Fin E→Prop):ℕ:=∑i,if i.val<t ∧ p i then 1 else 0
def mark (r:Bool) (a:ℕ) (i:Fin E):Words a:=if r then rightLabel a i else leftLabel a i
def relevant (r:Bool) (a:ℕ) (j i:Fin E):Prop:=if r then leftLabel a i=leftLabel a j else True
def when_ (r:Bool) (j:Fin E):ℕ:=if r then E+j.val else j.val
def factor (r:Bool) (a:ℕ):ℕ:=if r then (W a)^4 else (W a)^3
def tailFee (r:Bool) (a:ℕ):ℕ:=if r then (W a)^3 else (W a)^2

theorem words_card (a:ℕ):Fintype.card (Words a)=W a:=by simp [Words,Label,W]

set_option linter.unusedSimpArgs false in
theorem spoke (r:Bool) (j i:Fin E) (c:Words a) (ne:i≠j):
    term (stage E a (when_ r j) c) j i=
       factor r a*(if i.val<j.val ∧ relevant r a j i ∧ mark r a i=c then 1 else 0)+
       (if ¬i.val<j.val ∧ relevant r a j i then tailFee r a else 0):=by
  unfold term;rw [if_neg ne.symm]
  cases r
  · rw [show when_ false j=j.val from rfl,(left_stage j j c).1,(left_stage j j c).2,
      (left_stage j i c).1,(left_stage j i c).2,if_pos rfl,if_neg ne]
    simp only [factor,tailFee,mark,relevant,Bool.false_eq_true,if_false,true_and]
    by_cases hi:i.val<j.val <;> by_cases same:c=leftLabel a i
    all_goals simp_all only [if_true,if_false,and_self,and_true,and_false,false_and,not_true_eq_false,
      not_false_eq_true,pairWeight,words_card,zero_mul,mul_zero,mul_one,add_zero,zero_add,eq_comm (a:=leftLabel a i) (b:=c)]
    all_goals ring
  · rw [show when_ true j=E+j.val from rfl,(right_stage j j c).1,(right_stage j j c).2,
      (right_stage j i c).1,(right_stage j i c).2,if_pos rfl,if_neg ne]
    simp only [factor,tailFee,mark,relevant,if_true]
    by_cases hi:i.val<j.val <;> by_cases lr:leftLabel a j=leftLabel a i <;> by_cases same:c=rightLabel a i
    all_goals simp_all only [if_true,if_false,and_self,and_true,and_false,false_and,not_true_eq_false,
      not_false_eq_true,pairWeight,words_card,zero_mul,mul_zero,mul_one,add_zero,zero_add,
      eq_comm (a:=leftLabel a i) (b:=leftLabel a j),eq_comm (a:=rightLabel a i) (b:=c)]
    all_goals ring

theorem away (r:Bool) (j i k:Fin E) (c d:Words a) (hi:i≠j) (hk:k≠j):
    term (stage E a (when_ r j) c) i k=term (stage E a (when_ r j) d) i k:=by
  cases r
  · simp only [when_,Bool.false_eq_true,if_false,term,(left_stage j i _).1,(left_stage j i _).2,
      (left_stage j k _).1,(left_stage j k _).2,if_neg hi,if_neg hk]
  · simp only [when_,if_true,term,(right_stage j i _).1,(right_stage j i _).2,
      (right_stage j k _).1,(right_stage j k _).2,if_neg hi,if_neg hk]

theorem marginal (r:Bool) (j:Fin E):∃base:ℕ,∀c:Words a,
    score id id (stage E a (when_ r j) c)=base+2*factor r a*
      tallyAt j.val (fun i=>relevant r a j i ∧ mark r a i=c):=by
  classical
  let U:=Finset.univ.erase j
  let f (c:Words a):=term (stage E a (when_ r j) c)
  let outside:=∑i∈U,∑k∈U,f default i k
  let rest:=∑i∈U,if ¬i.val<j.val ∧ relevant r a j i then tailFee r a else 0
  refine ⟨(W a)^4+outside+2*rest,?_⟩
  intro c
  have both:(∑i∈U,∑k∈U,f c i k)=outside:=by
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro k hk
    exact away r j i k _ _ (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hk).1
  let flag:Fin E→ℕ:=fun i=>if i.val<j.val ∧ relevant r a j i ∧ mark r a i=c then 1 else 0
  have flagged:(∑i∈U,flag i)=tallyAt j.val (fun i=>relevant r a j i ∧ mark r a i=c):=by
    unfold tallyAt
    have h:flag j=0:=if_neg (by simp)
    calc (∑i∈U,flag i)=∑i,flag i:=by simpa only [h,add_zero] using Finset.sum_erase_add Finset.univ flag (Finset.mem_univ j)
         _=_:=Finset.sum_congr rfl (fun i _=>by dsimp only [flag];split <;> simp_all)
  have spokes:(∑i∈U,f c j i)=factor r a*tallyAt j.val (fun i=>relevant r a j i ∧ mark r a i=c)+rest:=by
    rw [←flagged,Finset.mul_sum];unfold rest;rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi=>spoke r j i c (Finset.mem_erase.mp hi).1)
  rw [total,focused j (f c) (term_comm _),both,spokes]
  have equal:f c j j=(W a)^4:=if_pos rfl
  rw [equal];ring

theorem least_loaded (r:Bool) (j:Fin E) (c:Words a):
    tallyAt j.val (fun i=>relevant r a j i ∧ mark r a i=mark r a j)≤
    tallyAt j.val (fun i=>relevant r a j i ∧ mark r a i=c):=by
  have min_:score id id (stage E a (when_ r j) (mark r a j))≤score id id (stage E a (when_ r j) c):=by
    cases r with | false=>exact left_minimum j c | true=>exact right_minimum j c
  obtain ⟨base,price⟩:=marginal (a:=a) r j
  rw [price,price,Nat.add_le_add_iff_left] at min_
  have Q:0<W a:=Nat.pow_pos (by decide)
  have pos:0<2*factor r a:=by cases r <;> simp only [factor,Bool.false_eq_true,if_false,if_true] <;> positivity
  exact (Nat.le_of_mul_le_mul_left min_ pos)

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.least_loaded
