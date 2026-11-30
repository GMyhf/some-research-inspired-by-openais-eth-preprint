import Paper7.GlobalSlotTarget

/-! Formal inclusion-exclusion on whole slots, keeping every coordinate in
each selected slot. Its exact coefficient multiplier is one precisely when
the monomial visits every slot. -/
noncomputable section
namespace Paper7.GlobalTaylor.Extraction
open GlobalSlot MvPolynomial Finset
open scoped Classical BigOperators
variable {I J:Type} [Fintype J]

def appears (b:I→J) (m:I→₀ℕ) (j:J):Prop:=∃i∈m.support,b i=j
def complete (b:I→J) (m:I→₀ℕ):Prop:=∀j,appears b m j
def kept (b:I→J) (m:I→₀ℕ) (u:J→Bool):Prop:=∀i∈m.support,u (b i)=true
def mask (b:I→J) (u:J→Bool):MvPolynomial I ℚ→+*MvPolynomial I ℚ:=eval₂Hom C (fun i=>if u (b i) then X i else 0)
def project (b:I→J) (P:MvPolynomial I ℚ):MvPolynomial I ℚ:=∑u:J→Bool,C (wgt u:ℚ)*mask b u P

omit [Fintype J] in
theorem mask_term (b:I→J) (u:J→Bool) (m:I→₀ℕ) (c:ℚ):
    mask b u (monomial m c)=if kept b m u then monomial m c else 0:=by
  by_cases live:kept b m u
  · rw [if_pos live,monomial_eq,map_mul,Finsupp.prod,map_prod];congr 1
    · simp [mask]
    · apply prod_congr rfl;intro i hi;simp [mask,live i hi]
  · rw [if_neg live,monomial_eq,map_mul,Finsupp.prod,map_prod]
    obtain ⟨i,off⟩:=not_forall.mp live;obtain ⟨hi,no⟩:=_root_.not_imp.mp off
    rw [prod_eq_zero hi (by simp [mask,no,Finsupp.mem_support_iff.mp hi]),mul_zero]

omit [Fintype J] in
theorem mask_coeff (b:I→J) (u:J→Bool) (m:I→₀ℕ) (P:MvPolynomial I ℚ):
    coeff m (mask b u P)=if kept b m u then coeff m P else 0:=by
  induction P using MvPolynomial.induction_on' with
  | monomial t c=>
    rw [mask_term];by_cases eq_:t=m
    · subst t;split_ifs <;>simp
    · split_ifs <;>simp [coeff_monomial,eq_]
  | add P Q hp hq=>rw [map_add,coeff_add,hp,hq,coeff_add];split_ifs <;>simp

theorem indicator (b:I→J) (m:I→₀ℕ) (u:J→Bool):
    (∏j,if appears b m j then (if u j then (1:ℚ) else 0) else 1)=if kept b m u then 1 else 0:=by
  by_cases h:kept b m u
  · rw [if_pos h];apply prod_eq_one;intro j _
    by_cases present:appears b m j
    · obtain ⟨i,hi,rfl⟩:=present;simp [appears,h i hi]
    · simp [present]
  · rw [if_neg h];obtain ⟨i,off⟩:=not_forall.mp h;obtain ⟨hi,no⟩:=_root_.not_imp.mp off
    apply prod_eq_zero (mem_univ (b i))
    have pres:appears b m (b i):=⟨i,hi,rfl⟩
    split_ifs;simp_all

theorem signed_indicator (b:I→J) (m:I→₀ℕ):
    mix (fun u=>if kept b m u then (1:ℚ) else 0)=if complete b m then 1 else 0:=by
  let f (j:J) (t:Bool):ℚ:=(if t then 1 else -1)*(if appears b m j then (if t then 1 else 0) else 1)
  have r (u:J→Bool):wgt u*(if kept b m u then (1:ℚ) else 0)=∏j,f j (u j):=by
    rw [←indicator,wgt,←prod_mul_distrib]
  have c (j:J):(∑t:Bool,f j t)=if appears b m j then 1 else 0:=by by_cases present:appears b m j <;>simp [f,present]
  unfold mix;simp_rw [r];rw [←Fintype.prod_sum];simp_rw [c]
  by_cases full:complete b m
  · rw [if_pos full];exact prod_eq_one (fun j _=>if_pos (full j))
  · rw [if_neg full];obtain ⟨j,no⟩:=not_forall.mp full;exact prod_eq_zero (mem_univ j) (if_neg no)

theorem project_coeff (b:I→J) (m:I→₀ℕ) (P:MvPolynomial I ℚ):
    coeff m (project b P)=if complete b m then coeff m P else 0:=by
  simp only [project,coeff_sum,coeff_C_mul,mask_coeff]
  have e (u:J→Bool):wgt u*(if kept b m u then coeff m P else 0)=(wgt u*(if kept b m u then (1:ℚ) else 0))*coeff m P:=by split_ifs <;>simp
  simp_rw [e];rw [←sum_mul];change mix _*_=_
  rw [signed_indicator];split_ifs <;>simp

end Paper7.GlobalTaylor.Extraction
#print axioms Paper7.GlobalTaylor.Extraction.project_coeff
