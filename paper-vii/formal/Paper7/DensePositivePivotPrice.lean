import Paper7.DensePositivePivot

/-! The finite query list is physically k+1 source calls. Each rational
marginal can be evaluated with a single common positive denominator.
The explicit integer factors bound even unreduced intermediate products. -/
noncomputable section
namespace Paper7.DensePositivePivot
open ProductContraction
open scoped BigOperators
variable {k:ℕ}
def samples (T:(Fin k→Bool)→ℕ):Fin (k+1)→ℕ:=fun i=>T (queries i)
def full (t:Fin (k+1)→ℕ) (i:Fin k):=t 0+t i.succ
def numTotal (t:Fin (k+1)→ℕ):=t 0*∏i,full t i
def numPart (t:Fin (k+1)→ℕ) (i:Fin k) (b:Bool):=
  t 0*∏j,if j=i then (if b then t i.succ else t 0) else full t j
def common (t:Fin (k+1)→ℕ):=t 0^k

theorem exact_fractions (T:(Fin k→Bool)→ℕ) (simple:ProductTable (fun x=>(T x:ℚ))) (pivot:0<T zero_):
    let t:=samples T
    total (fun x=>(T x:ℚ))=(numTotal t:ℚ)/common t ∧ ∀i bit,
      marginal (fun x=>(T x:ℚ)) i bit=(numPart t i bit:ℚ)/common t:=by
  let t:=samples T;let q:=fun x=>(T x:ℚ)
  have pos:q zero_≠0:=by change (T zero_:ℚ)≠0;exact_mod_cast pivot.ne'
  have den:(t 0:ℚ)≠0:=pos
  have table:=recovered q simple pos
  have sum_ (i:Fin k):1+ratio q i=(full t i:ℚ)/(t 0:ℚ):=by
    change 1+(t i.succ:ℚ)/(t 0:ℚ)=((t 0+t i.succ:ℕ):ℚ)/(t 0:ℚ)
    rw [Nat.cast_add,add_div,div_self den]
  have denom:(∏_i:Fin k,(t 0:ℚ))=(common t:ℚ):=by simp [common]
  constructor
  · rw [table.1];simp_rw [sum_]
    rw [Finset.prod_div_distrib,denom]
    simp only [numTotal,Nat.cast_mul,Nat.cast_prod]
    change (t 0:ℚ)*((∏i,(full t i:ℚ))/(common t:ℚ))=((t 0:ℚ)*∏i,(full t i:ℚ))/(common t:ℚ);ring
  · intro i b
    rw [table.2]
    let v:=fun j:Fin k=>if j=i then factor q i b else 1
    let u:=fun j:Fin k=>if j=i then 1 else 1+ratio q j
    have one_:(∏j,v j)=factor q i b:=by simp [v]
    have term_ (j:Fin k):v j*u j=(if j=i then (if b then t i.succ else t 0:ℕ) else full t j:ℚ)/(t 0:ℚ):=by
      by_cases hit:j=i
      · subst j;simp only [v,u,if_pos rfl,mul_one];cases b
        · exact (div_self den).symm
        · rfl
      · simp only [v,u,if_neg hit,one_mul];exact sum_ j
    change (t 0:ℚ)*factor q i b*(∏j,u j)=_
    rw [←one_,mul_assoc,←Finset.prod_mul_distrib]
    simp_rw [term_]
    rw [Finset.prod_div_distrib,denom]
    simp only [numPart,Nat.cast_mul,Nat.cast_prod,Nat.cast_ite]
    ring

theorem bit_bounds (p:ℕ) (t:Fin (k+1)→ℕ) (fit:∀i,t i<2^p):
    common t≤2^(p*k) ∧ numTotal t≤2^((p+1)*(k+1)) ∧
      ∀i b,numPart t i b≤2^((p+1)*(k+1)):=by
  have base: t 0≤2^(p+1):=(fit 0).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have sum_ (i:Fin k):full t i≤2^(p+1):=by rw [full,pow_succ];have h:=fit 0;have g:=fit i.succ;omega
  have prod_ (f:Fin k→ℕ) (cap:∀i,f i≤2^(p+1)):
      t 0*∏i,f i≤2^((p+1)*(k+1)):=by
    rw [pow_mul,pow_succ']
    apply Nat.mul_le_mul base
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (Finset.prod_le_prod' (fun i _=>cap i) : (∏i,f i)≤∏_i:Fin k,2^(p+1))
  refine ⟨by rw [common,pow_mul];exact Nat.pow_le_pow_left (fit 0).le _,prod_ _ sum_,?_⟩
  intro i b;apply prod_;intro j
  by_cases eq_:j=i
  · simp only [if_pos eq_];cases b
    · exact base
    · exact (fit _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · exact (if_neg eq_).le.trans (sum_ j)

def calls (T:(Fin k→Bool)→ℕ):List ℕ:=List.ofFn (samples T)
theorem query_count (T:(Fin k→Bool)→ℕ): (calls T).length=k+1:=List.length_ofFn

end Paper7.DensePositivePivot
#print axioms Paper7.DensePositivePivot.exact_fractions
#print axioms Paper7.DensePositivePivot.bit_bounds
#print axioms Paper7.DensePositivePivot.query_count
