import Paper7.FinitePrecisionCreatedFactors

/-! The only original entry calls are the all-zero assignment and the k
singletons. Their ratios recover the exact rational tensor, its total and
both marginals before converting the odd total at a fresh precision. -/
noncomputable section
namespace Paper7.DensePositivePivot
open ProductContraction FinitePrecision CreatedFactors
open scoped BigOperators
variable {k:ℕ}
def zero_ : Fin k→Bool:=fun _=>false
def single (i:Fin k) (j:Fin k):Bool:=decide (j=i)
def queries:Fin (k+1)→Fin k→Bool:=Fin.cases zero_ single
def ratio (T:(Fin k→Bool)→ℚ) (i:Fin k):=T (queries i.succ)/T (queries 0)
def factor (T:(Fin k→Bool)→ℚ) (i:Fin k) (b:Bool):=if b then ratio T i else 1

theorem original (T:(Fin k→Bool)→ℚ) (simple:ProductTable T) (pos:T zero_≠0):
    ∀X,T X=T (queries 0)*∏i,factor T i (X i):=by
  obtain ⟨c,f,form⟩:=simple
  have nz:c*(∏i,f i false)≠0:=by simpa only [form,zero_] using pos
  have base:(∏i,f i false)≠0:=(mul_ne_zero_iff.mp nz).2
  have all_:∀i,f i false≠0:=fun i=>(Finset.prod_ne_zero_iff.mp base) i (Finset.mem_univ _)
  have expand (X:Fin k→Bool):T X=T zero_*∏i,f i (X i)/f i false:=by
    rw [Finset.prod_div_distrib,form,form]
    change _=c*(∏i,f i false)* ((∏i,f i (X i))/(∏i,f i false))
    field_simp
  have one (i:Fin k):ratio T i=f i true/f i false:=by
    change T (single i)/T zero_=_
    rw [expand (single i),mul_div_cancel_left₀ _ pos]
    have one_ (j:Fin k):f j (single i j)/f j false=(if j=i then f i true/f i false else 1):=by
      by_cases eq_:j=i
      · subst j;simp [single]
      · simp [single,eq_,all_]
    simp only [one_,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  intro X
  rw [expand X]
  apply congrArg₂ (·*·) rfl
  apply Finset.prod_congr rfl;intro i _
  cases X i <;> simp [factor,all_,one]

theorem recovered (T:(Fin k→Bool)→ℚ) (simple:ProductTable T) (positive:T zero_≠0) :
    total T=T (queries 0)*∏i,(1+ratio T i) ∧
      ∀i b,marginal T i b=T (queries 0)*factor T i b*∏j,if j=i then 1 else 1+ratio T j:=by
  let f:=factor T
  have charts:T=(fun x=>T (queries 0)*∏i,f i (x i)):=funext (original T simple positive)
  have block_ (i:Fin k):(∑b:Bool,f i b)=1+ratio T i:=by simp [f,factor,add_comm]
  constructor
  · exact (congrArg total charts).trans ((total_product (T (queries 0)) f).trans (by simp only [block_]))
  · intro i b
    exact (congrArg (fun q=>marginal q i b) charts).trans ((marginal_product (T (queries 0)) f i b).trans (by simp only [block_];rfl))

theorem creation {p b:ℕ} (T:(Fin k→Bool)→Word p) (ok:Valid b T) (positive:normalize b T zero_≠0):
    let q:=fun x=>(normalize b T x:ℚ)
    ((total (normalize b T):ℤ):ℚ)=q (queries 0)*∏i,(1+ratio q i) ∧
      ∀i bit,((marginal (normalize b T) i bit:ℤ):ℚ)=
        q (queries 0)*factor q i bit*∏j,if j=i then 1 else 1+ratio q j:=by
  let q:=fun x=>(normalize b T x:ℚ)
  have nz:q zero_≠0:=by change ((normalize b T zero_:ℤ):ℚ)≠0;exact_mod_cast positive
  have h:=recovered q ok.simple nz
  refine ⟨?_,fun i bit=>?_⟩
  · exact (by simp only [total,Int.cast_sum];exact h.1)
  · change _=q (queries 0)*factor q i bit*_
    rw [←h.2 i bit]
    exact (map_marginal (Int.castRingHom ℚ) (normalize b T) i bit).symm

end Paper7.DensePositivePivot
#print axioms Paper7.DensePositivePivot.creation
