import Paper7.MainLayoutDenominator
import Paper7.MainHermiteAlgebra
import Paper7.FinitePrecisionHermiteEmitter

/-! A division-free factored representation of every actual physical row
in the Taylor chart centered at an integer node. -/

namespace Paper7.PhysicalChart

open MainLayout HermiteEmitter HermiteEmitter.Expr Polynomial Finset
open scoped Polynomial BigOperators

variable {Q:ℕ} {A V I F K:Type} [LinearOrder A] [Fintype A]

def factorial (n:ℕ) : Expr :=product n (fun h=>.value (h.val+1:ℕ))

def factor (t:ℤ) (S:Finset (Fin Q)) (h:Fin Q) : Expr :=
  if h∈S then .sub (.value (h.val+1:ℕ)) (.add .symbol (.value t))
  else .value (h.val+1:ℕ)

def beta (t:ℤ) (S:Finset (Fin Q)) : Expr :=.sub (product Q (factor t S)) (factorial Q)

theorem fact_product (n:ℕ) : (∏h:Fin n,(h.val+1))=n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun j=>j+1) n,Finset.prod_range_add_one_eq_factorial]

theorem factorial_poly (n:ℕ) : (factorial n).poly=C (n.factorial:ℤ) := by
  rw [factorial,poly_product,←fact_product]
  simp [poly]

theorem complement (S:Finset (Fin Q)) :
    (∏h∈univ\S,(h.val+1))=Q.factorial/siteDen S := by
  have h:=Finset.prod_sdiff (f:=fun h:Fin Q=>h.val+1) (Finset.subset_univ S)
  rw [fact_product] at h
  have positive:0<siteDen S:=Finset.prod_pos (fun _ _=>Nat.succ_pos _)
  change (∏h∈univ\S,(h.val+1))*siteDen S=Q.factorial at h
  rw [←h,Nat.mul_div_cancel _ positive]

theorem beta_poly (t:ℤ) (S:Finset (Fin Q)) :
    (beta t S).poly=C ((Q.factorial/siteDen S:ℕ):ℤ)*(taylor t (intBump S))-C (Q.factorial:ℤ) := by
  rw [beta,poly,factorial_poly,poly_product,←complement]
  have inc (z:Fin Q) (_:z∈S): (factor t S z).poly=C ((z.val+1:ℕ):ℤ)-(X+C t):=by
    simp_all [factor,poly]
  have exc (z:Fin Q) (hz:z∈univ\S): (factor t S z).poly=C ((z.val+1:ℕ):ℤ):=by
    simp [factor,poly,(Finset.mem_sdiff.mp hz).2]
  rw [←Finset.prod_sdiff (f:=fun z=>(factor t S z).poly) (Finset.subset_univ S),
    Finset.prod_congr rfl exc,Finset.prod_congr rfl inc]
  change _=_*(taylorAlgHom t (∏h∈S,(C ((h.val+1:ℕ):ℤ)-X)))-_
  simp only [map_prod,map_sub,taylorAlgHom_apply,taylor_C,taylor_X,Nat.cast_prod]

theorem factorial_nodes (n:ℕ) : (factorial n).nodes≤1+n*2 :=
  count_product _ _ 1 (fun _=>by rfl)

theorem beta_nodes (t:ℤ) (S:Finset (Fin Q)) : (beta t S).nodes≤8*Q+3 := by
  have each (h:Fin Q) : (factor t S h).nodes≤5:=by
    by_cases hh:h∈S <;> simp [factor,hh,nodes]
  have p:=count_product Q (factor t S) 5 each
  change (product Q (factor t S)).nodes+(factorial Q).nodes+1≤_
  have hn:=factorial_nodes Q
  omega

def common (k Q:ℕ) : Expr :=.mul (factorial k) (factorial Q)

theorem common_poly (k Q:ℕ) : (common k Q).poly=C ((k.factorial*Q.factorial:ℕ):ℤ) := by
  rw [common,poly,factorial_poly,factorial_poly,Nat.cast_mul,map_mul]

theorem common_nodes (k Q:ℕ) : (common k Q).nodes≤2*(k+Q)+3:=by
  change (factorial k).nodes+(factorial Q).nodes+1≤_
  have hk:=factorial_nodes k
  have hq:=factorial_nodes Q
  omega

omit [Fintype A] in
theorem entry (t:ℤ) (lo k:ℕ) (u y:Label (Fin Q) A) :
    taylor t (intRow lo k u y)=
      (if u=y then (common k Q).poly else 0)+
      C (intMatrix lo k u y)*(beta t (mismatch u y)).poly := by
  simp only [intRow,map_add,taylor_mul,taylor_C,beta_poly,common_poly,Nat.cast_mul,map_mul]
  by_cases h:u=y <;> simp [h,map_sub] <;> ring

variable {D:ℕ} (e:Label (Fin Q) A≃Fin D) [Fintype V] [DecidableEq V]
variable {target:I→V} {owner:I→F} (P:Packing (Fin Q) A V I F K target owner)

def selected (i:I) (v:V) (y:Fin D) : Bool:=decide (P.cells (P.place i).1 (e.symm y)=some v)

omit [Fintype V] in
theorem physical (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:ℕ) :
    (taylor t (intPhysical P lo k i v)).coeff j=
      (if v=target i then (common k Q).poly.coeff j else 0)+
      ∑y:Fin D,if selected e P i v y then intMatrix lo k (P.place i).2 (e.symm y)*
        (beta t (mismatch (P.place i).2 (e.symm y))).poly.coeff j else 0 := by
  let u:Label (Fin Q) A:=(P.place i).2
  let cell:=P.cells (P.place i).1
  have one (y:Label (Fin Q) A) :
      (taylor t (if cell y=some v then intRow lo k u y else 0)).coeff j=
        (if y=u then (if v=target i then (common k Q).poly.coeff j else 0) else 0)+
        (if cell y=some v then intMatrix lo k u y*(beta t (mismatch u y)).poly.coeff j else 0):=by
    by_cases h:y=u
    · subst y
      have hc:cell u=some (target i):=P.source i
      by_cases hv:v=target i
      · simp [hc,hv,entry]
      · simp [hc,hv,Ne.symm hv]
    · by_cases hv:cell y=some v <;> simp [h,hv,entry,Ne.symm h]
  change (taylor t (∑y,if cell y=some v then intRow lo k u y else 0)).coeff j=_
  rw [map_sum,finset_sum_coeff]
  simp_rw [one]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  apply Fintype.sum_equiv e
  intro y
  simp [selected,cell,u]

omit [Fintype V] in
theorem rational (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:ℕ) :
    ((taylor t (intPhysical P lo k i v)).coeff j:ℚ)=
      ((k.factorial*Q.factorial:ℕ):ℚ)*(taylor (t:ℚ)
        (P.physicalRow (alternator lo k) node i v)).coeff j := by
  have h:=MainHermite.map_taylor_coeff (Int.castRingHom ℚ) t (intPhysical P lo k i v) j
  simpa only [Int.coe_castRingHom,cleared_physical,taylor_mul,taylor_C,coeff_C_mul] using h

#print axioms entry
#print axioms physical
#print axioms rational

end Paper7.PhysicalChart
