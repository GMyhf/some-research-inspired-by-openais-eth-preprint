import Paper7.FinitePrecisionCreatedFactors

/-! Exactly one all-zero and one singleton query per binary port suffice
for a nonzero-pivot simple rational creation table. -/

namespace Paper7.PivotQueries

open ProductContraction
open scoped BigOperators

variable {J:Type} [Fintype J] [DecidableEq J]

def zeroBits : J→Bool := fun _=>false
def singleton (i j:J) : Bool := decide (j=i)

def observations (T:(J→Bool)→ℚ) : Option J→ℚ
  | none=>T zeroBits
  | some i=>T (singleton i)

def ratio (d:Option J→ℚ) (i:J) := d (some i)/d none

def recovery (d:Option J→ℚ) (x:J→Bool) := d none*∏i,if x i then ratio d i else 1

theorem recover (T:(J→Bool)→ℚ) (simple:ProductTable T) (hp:T zeroBits≠0) (x:J→Bool) :
    recovery (observations T) x=T x := by
  classical
  obtain ⟨c,f,e⟩:=simple
  have hp':c*∏i,f i false≠0:=by simpa only [e,zeroBits] using hp
  have hc:=left_ne_zero_of_mul hp'
  have hf (i:J):f i false≠0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp')) i (Finset.mem_univ _)
  have eq (y:J→Bool) : T y/T zeroBits=∏i,f i (y i)/f i false := by
    rw [e y,e zeroBits,Finset.prod_div_distrib]
    exact mul_div_mul_left _ _ hc
  have hr (i:J) : ratio (observations T) i=f i true/f i false := by
    rw [ratio,observations,observations,eq,Finset.prod_eq_single i]
    · simp [singleton]
    · intro j _ hj;simp [singleton,hj,hf]
    · simp
  have h (i:J) : (if x i then ratio (observations T) i else 1)=f i (x i)/f i false := by
    cases h:x i <;> simp [hr,hf]
  rw [recovery,observations]
  simp_rw [h]
  rw [←eq]
  field_simp

def recoveredTotal (d:Option J→ℚ) := d none*∏i,(1+ratio d i)

def recoveredMarginal (d:Option J→ℚ) (i:J) (v:Bool) :=
  d none*(if v then ratio d i else 1)*∏j,if j=i then 1 else 1+ratio d j

theorem query_total (T:(J→Bool)→ℚ) (simple:ProductTable T) (hp:T zeroBits≠0) :
    recoveredTotal (observations T)=total T := by
  let d:=observations T
  have he:T=(fun x=>d none*∏i,if x i then ratio d i else 1) := funext (fun x=>(recover T simple hp x).symm)
  have h (i:J): (∑x:Bool,if x then ratio d i else 1)=1+ratio d i := by simp [Fintype.univ_bool,add_comm]
  conv_rhs=>rw [he,total_product (d none) (fun i (v:Bool)=>if v then ratio d i else 1)]
  simp only [h,recoveredTotal,d]

theorem query_marginal (T:(J→Bool)→ℚ) (simple:ProductTable T) (hp:T zeroBits≠0) (i:J) (v:Bool) :
    recoveredMarginal (observations T) i v=marginal T i v := by
  let d:=observations T
  have he:T=(fun x=>d none*∏i,if x i then ratio d i else 1) := funext (fun x=>(recover T simple hp x).symm)
  have h (j:J): (∑x:Bool,if x then ratio d j else 1)=1+ratio d j := by simp [Fintype.univ_bool,add_comm]
  conv_rhs=>rw [he,marginal_product (d none) (fun j (z:Bool)=>if z then ratio d j else 1) i v]
  simp only [h,recoveredMarginal,d]

omit [DecidableEq J] in
theorem query_count : Fintype.card (Option J)=Fintype.card J+1 := Fintype.card_option

#print axioms recover
#print axioms query_total
#print axioms query_marginal
#print axioms query_count

end Paper7.PivotQueries
