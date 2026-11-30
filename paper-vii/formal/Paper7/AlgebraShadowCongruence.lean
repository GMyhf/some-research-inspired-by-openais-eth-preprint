import Paper7.AlgebraPrecisionBudget

/-! Congruence and integrality for the entire rational Hermite dot
product. The coefficient ring may itself contain the independent
whole vertex tables and the nilpotent jet variable. -/

namespace Paper7.NativeCongruence

open TruncatedProbeMenu NativeCauchy NativeMesh NativeBudget NativeProbes Polynomial Finset
open scoped Polynomial BigOperators

variable {A R : Type} [CommRing A] [CommRing R] [Algebra ℚ R]

def Close (ι:A→+*R) (p:ℕ) (x y:R) := ∃e:A,x=y+(2:R)^p*ι e

omit [Algebra ℚ R] in
theorem refl (ι:A→+*R) (p:ℕ) (x:R) : Close ι p x x := ⟨0,by simp⟩

omit [Algebra ℚ R] in
theorem sum_close (ι:A→+*R) {p:ℕ} {I:Type} (S:Finset I) (f g:I→R) (h:∀i∈S,Close ι p (f i) (g i)) :
    Close ι p (∑i∈S,f i) (∑i∈S,g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨z,hz⟩:=h i (mem_insert_self ..)
    obtain ⟨w,hw⟩:=ih (fun j hj=>h j (mem_insert_of_mem hj))
    refine ⟨z+w,?_⟩;rw [sum_insert hi,sum_insert hi,map_add,hz,hw];ring

omit [Algebra ℚ R] in
theorem product (ι:A→+*R) {p:ℕ} {I:Type} (S:Finset I) (f:I→R) (g:I→A) (h:∀i∈S,Close ι p (f i) (ι (g i))) :
    Close ι p (∏i∈S,f i) (ι (∏i∈S,g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨z,hz⟩:=h i (mem_insert_self ..)
    obtain ⟨w,hw⟩:=ih (fun j hj=>h j (mem_insert_of_mem hj))
    refine ⟨z*(∏j∈s,g j)+g i*w+(2:A)^p*z*w,?_⟩
    rw [prod_insert hi,prod_insert hi,hz,hw]
    simp only [map_add,map_mul,map_pow,map_ofNat];ring

omit [Algebra ℚ R] in
theorem combine (ι:A→+*R) {p q:ℕ} {x y z:R} (h:Close ι (p+q) x y) {c:A} (hc:(2:R)^q*z=ι c) :
    Close ι p (z*x) (z*y) := by
  obtain ⟨v,e⟩:=h;refine ⟨c*v,?_⟩
  rw [e,map_mul,←hc,pow_add];ring

omit [Algebra ℚ R] in
theorem trans (ι:A→+*R) {p:ℕ} {x y z:R} (a:Close ι p x y) (b:Close ι p y z) : Close ι p x z := by
  obtain ⟨e,he⟩:=a;obtain ⟨d,hd⟩:=b;refine ⟨e+d,?_⟩;rw [he,hd,map_add];ring

omit [Algebra ℚ R] in
theorem integral (ι:A→+*R) {p:ℕ} {x:R} {y:A} (a:Close ι p x (ι y)) : x∈ι.range := by
  obtain ⟨e,h⟩:=a;exact ⟨y+(2:A)^p*e,by simp only [h,map_add,map_mul,map_pow,map_ofNat]⟩

omit [Algebra ℚ R] in
theorem inverse_map (ι:A→+*R) (v:A) (h:IsUnit v) : ι (Ring.inverse v)=Ring.inverse (ι v) := by
  apply (h.map ι).mul_right_cancel
  rw [←map_mul,Ring.inverse_mul_cancel _ h,map_one,Ring.inverse_mul_cancel _ (h.map ι)]

omit [Algebra ℚ R] in
theorem basis_map {n:ℕ} (ι:A→+*R) (z:Fin n→A) (h:Separated z) (i:Fin n) :
    (NativeProbes.basis z i).map ι=NativeProbes.basis (ι ∘ z) i := by
  have aux (T:Finset (Fin n)) (hn:∀j∈T,i≠j) : IsUnit (∏j∈T,(z i-z j)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T no ih => rw [prod_insert no];exact (h i j (hn j (mem_insert_self ..))).mul (ih (fun k hk=>hn k (mem_insert_of_mem hk)))
  have hu : IsUnit (den z i):=aux _ (fun _ hh=>(mem_erase.mp hh).1.symm)
  have hd : ι (den z i)=den (ι ∘ z) i := by simp [den]
  have iv:=inverse_map ι (den z i) hu
  rw [NativeProbes.basis,Polynomial.map_mul,Polynomial.map_C,iv,hd]
  simp only [NativeProbes.basis,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply]

omit [Algebra ℚ R] in
theorem probes {n:ℕ} (ι:A→+*R) (z:Fin n→A) (h:Separated z) (p:ℕ) (x y:Fin n→R)
    (eq:∀i,Close ι p (x i) (y i)) (q:ℕ) (j:Fin q) :
    Close ι p (retain (ι ∘ z) x q j) (retain (ι ∘ z) y q j) := by
  simp only [retain,interpolate,finset_sum_coeff,coeff_C_mul]
  apply sum_close;intro i _
  obtain ⟨w,hw⟩:=eq i
  refine ⟨w*(NativeProbes.basis z i).coeff j,?_⟩
  rw [hw,map_mul,←basis_map _ _ h,coeff_map];ring

theorem origin (ι:A→+*R) (κ:Base→+*A)
    (comm:ι.comp κ=(algebraMap ℚ R).comp rationalMap) {a u M p:ℕ} (hu:u≤M)
    (x y:(t:Points a u)→Fin (count (height M u) t)→R)
    (eq:∀t j,Close ι (p+extra M t) (x t j) (y t j)) :
    Close ι p (NativeHermite.recover value distinct (count (height M u)) (period a) x)
      (NativeHermite.recover value distinct (count (height M u)) (period a) y) := by
  unfold NativeHermite.recover
  apply sum_close;intro t _;apply sum_close;intro j _
  obtain ⟨v,hv⟩:=row_budget t hu j
  apply combine ι (eq t j) (c:=κ v)
  have hh:=congrArg (algebraMap ℚ R) hv
  rw [map_mul,map_pow,map_ofNat] at hh
  exact hh.symm.trans (DFunLike.congr_fun comm v).symm

#print axioms product
#print axioms probes
#print axioms origin

end Paper7.NativeCongruence
