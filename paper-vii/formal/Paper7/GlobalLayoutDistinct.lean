import Paper7.GlobalLayoutTraces

/-! One leaf test per distinct raw sign visited on a realized execution.
Repeated queries to the same sign have a single factor. -/
noncomputable section
namespace Paper7.GlobalLayout.Query
open Finset Cube MvPolynomial BooleanSection
open scoped BigOperators Classical
variable {A:Type} [DecidableEq A]

def record (c:Tree A) (x:A→Bool) (a:A):Option Bool:=if a∈reads x c then some (x a) else none

theorem record_iff (c:Tree A) (x y:A→Bool):record c x=record c y↔∀a∈reads x c,x a=y a:=by
  constructor
  · intro h a ha;have e:=congrFun h a
    by_cases hy:a∈reads y c
    · simpa [record,ha,hy] using e
    · simp [record,ha,hy] at e
  · intro h;have same_:=(same c x y h).2
    funext a;by_cases ha:a∈reads x c
    · have hy:=same_ ▸ ha;simp [record,ha,hy,h _ ha]
    · have hy:a∉reads y c:=fun h=>ha (same_ ▸ h);simp [record,ha,hy]

def lit (x:A→Bool) (a:A):P A:=if x a then X a else 1-X a
def product_ (c:Tree A) (x:A→Bool):P A:=∏a∈reads x c,lit x a

omit [DecidableEq A] in
theorem lit_value (x y:A→Bool) (a:A):value (lit x a) y=if x a=y a then 1 else 0:=by
  cases h:x a <;> cases j:y a <;>simp [value,lit,h,j,bitValue]

theorem product_value (c:Tree A) (x y:A→Bool):
    value (product_ c x) y=if record c y=record c x then 1 else 0:=by
  unfold product_ value;rw [map_prod];change (∏a∈reads x c,value (lit x a) y)=_
  simp_rw [lit_value]
  by_cases h:record c x=record c y
  · rw [if_pos h.symm];apply prod_eq_one;intro a ha;rw [if_pos ((record_iff ..).mp h a ha)]
  · rw [if_neg (Ne.symm h)];rw [record_iff] at h;push_neg at h;obtain ⟨a,ha,d⟩:=h
    exact prod_eq_zero ha (if_neg d)

theorem product_degree (c:Tree A) (x:A→Bool):(product_ c x).totalDegree≤(reads x c).card:=by
  apply (totalDegree_finset_prod ..).trans
  calc _≤∑_a∈reads x c,1:=by
         apply sum_le_sum;intro a _;unfold lit;split
         · simp
         · apply (totalDegree_sub ..).trans;simp
       _=_:=by simp

theorem sharp_distinct {m K:ℕ} (pos:0<K) (c:Tree (Address m K)) (correct:∀x,output x c=true↔wins x):
    ∃x,¬wins x ∧ (reads x c).card=m*K:=by
  obtain ⟨x,no_,lo⟩:=trace_bound pos (record c) (fun x y e=>by
    rw [←correct,←correct,(same c x y ((record_iff ..).mp e)).1]) (fun x=>(reads x c).card)
    (product_ c) (fun x y=>by rw [product_value]) (product_degree c)
  exact ⟨x,no_,le_antisymm (by simpa using (card_le_univ (reads x c))) lo⟩

end Paper7.GlobalLayout.Query
#print axioms Paper7.GlobalLayout.Query.sharp_distinct
