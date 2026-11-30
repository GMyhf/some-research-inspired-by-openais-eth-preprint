import Paper7.AlgebraTourMarginals

/-! The original explicit second moment and central tail constants
under the uniform law on all true Hamiltonian graphs. -/

namespace Paper7.TourMarginals
open Equiv Equiv.Perm Finset CycleCompletion MainAverage
open scoped Classical BigOperators
variable {X:Type} [Fintype X] [DecidableEq X]
variable {N:ℕ} (size:Fintype.card X=N+3)

noncomputable def load (R:Finset (Arc X)) (f:Spanning X):ℚ := ∑e:↥R,bit f e.val

theorem arc_size : Fintype.card (Arc X)=Fintype.card X*(Fintype.card X-1) := by
  let e:Arc X≃Σv:X,Except v:=
    {toFun:=fun p=>⟨p.val.1,⟨p.val.2,p.property.symm⟩⟩
     invFun:=fun z=>⟨(z.1,z.2.val),z.2.property.symm⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp 

include size

theorem load_mean (R:Finset (Arc X)) : mean (load R)=R.card/(N+2:ℕ) := by
  unfold load;rw [mean_sum];simp only [one_probability size,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

theorem load_second (R:Finset (Arc X)) :
    mean (fun f:Spanning X=>(load R f)^2)≤
      (R.card:ℚ)/(N+2:ℕ)+R.card*(R.card-1:ℚ)/(((N+2:ℕ):ℚ)*(N+1:ℕ)) := by
  let a:ℚ:=1/(N+2:ℕ)
  let b:ℚ:=1/(((N+2:ℕ):ℚ)*(N+1:ℕ))
  have terms (i j:↥R):mean (fun f:Spanning X=>bit f i.val*bit f j.val)≤ if i=j then a else b:=by
    split
    · next eq=>
      subst j
      have idem (f:Spanning X):bit f i.val*bit f i.val=bit f i.val:=by
        unfold bit indicator;split <;> norm_num
      simp_rw [idem];exact (one_probability size _).le
    · next ne=>
      rw [pair_probability size _ _ (fun h=>ne (Subtype.ext h))]
      split
      · exact le_rfl
      · dsimp [b];positivity
  have row (i:↥R):(∑j:↥R,if i=j then a else b)=a+((R.card:ℚ)-1)*b:=by
    rw [←sum_erase_add (s:=univ) _ (mem_univ i)]
    simp only 
    have others:(∑j∈(univ.erase i),if i=j then a else b)=((univ.erase i).card:ℕ)*b:=by
      calc
        _=∑_j∈(univ.erase i),b:=by apply sum_congr rfl;intro j hj;rw [if_neg (mem_erase.mp hj).1.symm]
        _=_:=by simp
    rw [others,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_coe,Nat.cast_sub (by simpa using (card_pos.mpr ⟨i.val,i.property⟩))]
    push_cast;ring
  unfold load
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [mean_sum];simp_rw [mean_sum]
  calc
    _≤∑i:↥R,∑j:↥R,if i=j then a else b:=by apply sum_le_sum;intro i _;exact sum_le_sum (fun j _=>terms i j)
    _=_:=by simp only [row,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul];dsimp [a,b];ring

theorem variance (R:Finset (Arc X)) :
    mean (fun f:Spanning X=>(load R f-R.card/(N+2:ℕ))^2) ≤
      (R.card:ℚ)/(N+2:ℕ)+R.card*(R.card-1:ℚ)/(((N+2:ℕ):ℚ)^2*(N+1:ℕ)) := by
  have pc:0<Fintype.card (Spanning X):=by rw [count_spanning (by omega)];exact Nat.factorial_pos _
  letI:=Fintype.card_pos_iff.mp pc
  let A:ℚ:=(N+2:ℕ)
  let B:ℚ:=(N+1:ℕ)
  let r:ℚ:=R.card
  have pa:0<A:=by dsimp [A];positivity
  have pb:0<B:=by dsimp [B];positivity
  have ab:A=B+1:=by dsimp [A,B];push_cast;ring
  have exp (f:Spanning X):(load R f-r/A)^2=(load R f)^2-(2*r/A)*load R f+(r/A)^2:=by ring
  change mean (fun f=>(load R f-r/A)^2)≤r/A+r*(r-1)/(A^2*B)
  simp_rw [exp]
  rw [mean_add,mean_sub,AnalysisSplit.mean_scale,mean_const,load_mean size]
  have second:=load_second size R
  change mean (fun f=>(load R f)^2)≤r/A+r*(r-1)/(A*B) at second
  change mean (fun f=>(load R f)^2)-(2*r/A)*(r/A)+(r/A)^2≤_
  calc
    _≤r/A+r*(r-1)/(A*B)-(2*r/A)*(r/A)+(r/A)^2:=by linarith
    _=r/A+r*(r-1)/(A^2*B)-r/A^2:=by rw [ab];field_simp;ring
    _≤_:=by
      have :0≤r/A^2:=by dsimp [r];positivity
      linarith only [this]

theorem threeN (R:Finset (Arc X)) (four:4≤N+3) :
    mean (fun f:Spanning X=>(load R f-R.card/(N+2:ℕ))^2)≤3*(N+3:ℕ) := by
  let A:ℚ:=(N+2:ℕ)
  let B:ℚ:=(N+1:ℕ)
  let V:ℚ:=(N+3:ℕ)
  let r:ℚ:=R.card
  have pa:0<A:=by dsimp [A];positivity
  have pb:0<B:=by dsimp [B];positivity
  have pv:0≤V:=by dsimp [V];positivity
  have pr:0≤r:=by dsimp [r];positivity
  have count:R.card≤(N+3)*(N+2):=by
    have c:=card_le_univ R;rw [arc_size,size,show N+3-1=N+2 by omega] at c;exact c
  have cr:r≤V*A:=by dsimp only [r,V,A];exact_mod_cast count
  have vb:V≤2*B:=by dsimp [V,B];push_cast;exact_mod_cast (show N+3≤2*(N+1) by omega)
  have pden:0<A^2*B:=by positivity
  apply (variance size R).trans
  change r/A+r*(r-1)/(A^2*B)≤3*V
  have term:r*(r-1)/(A^2*B)≤2*V:=by
    apply (div_le_iff₀ pden).mpr
    calc
      r*(r-1)≤r*r:=by nlinarith only [pr]
      _≤(V*A)*(V*A):=mul_le_mul cr cr pr (mul_nonneg pv pa.le)
      _≤2*V*(A^2*B):=by nlinarith only [mul_nonneg (sub_nonneg.mpr vb) (mul_nonneg pv (sq_nonneg A))]
  linarith only [term,(div_le_iff₀ pa).mpr cr]

#print axioms arc_size
#print axioms load_mean
#print axioms load_second
#print axioms variance
#print axioms threeN
end Paper7.TourMarginals
