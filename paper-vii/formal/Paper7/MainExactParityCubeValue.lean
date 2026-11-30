import Paper7.MainExactParityIndependent

/-! Evaluate the actual independent-incidence cube polynomial and detect its
full support with the Boolean difference, even for a non-multilinear rival. -/
namespace Paper7.MainExactParity
open MvPolynomial
open scoped BigOperators Classical
variable {F:Type} [Fintype F] (s:F→ℕ)

theorem indicator_leading (j:ℕ):(indicator (j+1)).coeff (j+1)=scalar (j+1):=by
  have vanish:(indicator j).coeff (j+1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rw [indicator_degree];omega)
  have high: (descPochhammer ℚ (j+1)).coeff (j+1)=1:=by
    simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ (j+1)).coeff_natDegree
  rw [indicator,Polynomial.coeff_add,Polynomial.coeff_C_mul,vanish,high,zero_add,mul_one]

noncomputable def rowBits (U:Finset (Port s)) (f:F):Finset (Fin (s f)):=
  Finset.univ.filter (fun j=>(⟨f,j⟩:Port s)∈U)

omit [Fintype F] in
theorem cube_value (U:Finset (Port s)) (f:F):
    eval (MainDifferences.point U) (cubeRow s f)=MainCubeParity.value (rowBits s U f):=by
  have bit (j:Fin (s f)):1-(2:ℚ)*MainDifferences.point U (⟨f,j⟩:Port s)=if (⟨f,j⟩:Port s)∈U then -1 else 1:=by
    by_cases h:(⟨f,j⟩:Port s)∈U <;> norm_num [MainDifferences.point,h]
  simp only [cubeRow,map_mul,eval_C,map_add,map_one,map_prod,map_sub,eval_X,bit]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,one_pow,mul_one]
  unfold MainCubeParity.value rowBits
  ring

theorem cube_product (U:Finset (Port s)):
    eval (MainDifferences.point U) (independent s)=∏ f,MainCubeParity.value (rowBits s U f):=by
  simp only [independent,map_prod,cube_value]

theorem minimal (P:MvPolynomial (Port s) ℚ)
    (accept:∀U,eval (MainDifferences.point U) P=∏ f,MainCubeParity.value (rowBits s U f)):
    (∑f,s f)≤P.totalDegree:=by
  let d:Port s→₀ℕ:=BoxTop.exponent 1
  have top:d.support=Finset.univ:=by ext i;simp [d,Finsupp.mem_support_iff]
  have dn:coeff d (independent s)≠0:=independent_nonzero s
  have unique (m:Port s→₀ℕ) (hm:m∈(independent s).support)
      (supp:m.support=Finset.univ):m=d:=by
    ext i
    have b: m i≤1:=(monomial_le_degreeOf i hm).trans (port_bound s i)
    have n: m i≠0:=Finsupp.mem_support_iff.mp (by rw [supp];exact Finset.mem_univ i)
    change m i=1
    omega
  have nz:MainDifferences.diff Finset.univ (fun U=>eval (MainDifferences.point U) (independent s))≠0:=by
    rw [MainDifferences.diff_coefficient,Finset.sum_eq_single d]
    · simpa only [top,if_true] using dn
    · intro m hm ne;exact if_neg (fun same=>ne (unique m hm same))
    · intro absent;exact False.elim (absent (mem_support_iff.mpr dn))
  by_contra! less
  apply nz
  have eq:(fun U=>eval (MainDifferences.point U) (independent s))=(fun U=>eval (MainDifferences.point U) P):=by
    funext U;rw [cube_product,accept]
  rw [eq,MainDifferences.diff_coefficient]
  apply Finset.sum_eq_zero
  intro m hm
  apply if_neg
  intro same
  have b:=MainDifferences.card_support_le_degree P hm
  rw [same,Finset.card_univ] at b
  simp only [Port,Fintype.card_sigma,Fintype.card_fin] at b
  omega

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.minimal
