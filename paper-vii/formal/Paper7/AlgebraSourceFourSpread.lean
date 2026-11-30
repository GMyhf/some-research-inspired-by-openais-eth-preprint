import Paper7.AlgebraPairBias
import Paper7.AlgebraSwitchRing

/-! The original full four-vertex block sample. All floor(N/4) blocks are
retained, with their four consecutive positions in a uniform permutation.
The pair covariance is proved from the actual disjoint-eight-endpoint law. -/

namespace Paper7.SourceFourSpread
open Finset Function MainAverage DrawLaw TourSampling
open scoped Classical BigOperators
variable {N k:ℕ} {Q:Type} [Fintype Q]

def slot:End4→Fin 4:=Sum.elim (fun x=>if x then 1 else 0) (fun x=>if x then 3 else 2)

theorem slot_inj:Injective slot:=by decide

def actual (fit:4*k≤N) (i:Fin k):End4↪Fin N where
  toFun x:=HCSwitch.index fit (i,slot x)
  inj' :=fun _ _ h=>slot_inj (congrArg Prod.snd (HCSwitch.index_injective fit h))

def both (fit:4*k≤N) (i j:Fin k) (ne:i≠j):End8↪Fin N where
  toFun:=Sum.elim (actual fit i) (actual fit j)
  inj' :=by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((actual fit i).injective h)
    · exact False.elim (ne (congrArg Prod.fst (HCSwitch.index_injective fit h)))
    · exact False.elim (ne (congrArg Prod.fst (HCSwitch.index_injective fit h)).symm)
    · exact congrArg Sum.inr ((actual fit j).injective h)

def value (fit:4*k≤N) (f:(End4↪Fin N)→ℚ) (i:Fin k) (σ:Equiv.Perm (Fin N)):ℚ:=f (project (actual fit i) σ)

theorem avg (fit:4*k≤N) (f:(End4↪Fin N)→ℚ) (i:Fin k):mean (value fit f i)=mean f:=uniform (actual fit i) f

theorem pair (large:8≤N) (fit:4*k≤N) (f:(End4↪Fin N)→ℚ) (bound:∀p,|f p|≤1) (i j:Fin k) (ne:i≠j):
    |mean (fun σ=>value fit f i σ*value fit f j σ)-(mean f)^2|≤32/N:=by
  letI:Nonempty (End4↪Fin N):=⟨actual fit i⟩
  let g:(End4↪Fin N)×(End4↪Fin N)→ℚ:=fun p=>f p.1*f p.2
  have cap(p:_):|g p|≤1:=by rw [show |g p|=|f p.1| * |f p.2| from abs_mul ..];simpa using mul_le_mul (bound p.1) (bound p.2) (abs_nonneg _) (by norm_num:(0:ℚ)≤1)
  have product:mean g=(mean f)^2:=by rw [pow_two];exact PairBias.independent f f
  have equality:mean (fun σ=>value fit f i σ*value fit f j σ)=mean (fun p:End8↪Fin N=>g (split p)):=by
    exact uniform (both fit i j ne) (fun p=>g (split p))
  rw [equality,←product];exact four large g cap

theorem spread (large:8≤N) (fit:4*k≤N) (f:(End4↪Fin N)→ℚ) (bound:∀p,|f p|≤1):
    mean (fun σ=>((∑i:Fin k,value fit f i σ)-k*mean f)^2)≤33*k:=by
  let v:=value fit f
  let m:=mean f
  have c(i:Fin k):mean (v i)=m:=avg fit f i
  have prod(i j:Fin k):mean (fun σ=>(v i σ-m)*(v j σ-m))=mean (fun σ=>v i σ*v j σ)-m^2:=by
    have form(σ:Equiv.Perm (Fin N)):(v i σ-m)*(v j σ-m)=(v i σ*v j σ-m*v i σ)-m*v j σ+m^2:=by ring
    simp_rw [form];rw [mean_add,mean_sub,mean_sub,mean_const,AnalysisSplit.mean_scale,AnalysisSplit.mean_scale,c,c];ring
  have cov(i j:Fin k):mean (fun σ=>(v i σ-m)*(v j σ-m))≤(if j=i then 1 else 0)+32/N:=by
    rw [prod];by_cases e:j=i
    · subst j;rw [if_pos rfl]
      have vx(σ):v i σ*v i σ≤1:=by
        have h:=bound (project (actual fit i) σ)
        have y:|v i σ|^2≤(1:ℚ)^2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h
        rw [sq_abs,one_pow,pow_two] at y;exact y
      have w:=(mean_mono vx).trans_eq (mean_const 1)
      linarith only [w,sq_nonneg m,show (0:ℚ)≤32/N by positivity]
    · rw [if_neg e,zero_add]
      exact (le_abs_self _).trans (pair large fit f bound i j (Ne.symm e))
  have row(i:Fin k):(∑j:Fin k,((if j=i then (1:ℚ) else 0)+32/N))≤33:=by
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have npos:(0:ℚ)<N:=by exact_mod_cast (show 0<N by omega)
    have kn:(k:ℚ)≤N:=by exact_mod_cast (show k≤N by omega)
    rw [←mul_div_assoc]
    have h:↑k*32/(N:ℚ)≤32:=(div_le_iff₀ npos).mpr (by linarith)
    linarith
  have sums(σ:Equiv.Perm (Fin N)):(∑i:Fin k,value fit f i σ)-k*mean f=∑i:Fin k,(v i σ-m):=by simp [v,m,sum_sub_distrib]
  simp_rw [sums,pow_two,sum_mul,mul_sum]
  rw [mean_sum]
  calc
    _≤∑i:Fin k,(33:ℚ):=by
      apply sum_le_sum;intro i _;rw [mean_sum]
      exact (sum_le_sum (fun j _=>cov i j)).trans (row i)
    _=_:=by simp [mul_comm]

theorem common (large:8≤N) (fit:4*k≤N) (f:Q→(End4↪Fin N)→ℚ) (bound:∀q p,|f q p|≤1):
    ∃σ:Equiv.Perm (Fin N),∀q,((∑i:Fin k,value fit (f q) i σ)-k*mean (f q))^2≤33*Fintype.card Q*k:=by
  let err(σ:Equiv.Perm (Fin N))(q:Q):=((∑i:Fin k,value fit (f q) i σ)-k*mean (f q))^2
  obtain ⟨σ,h⟩:=exists_le_mean (fun σ=>∑q,err σ q)
  rw [mean_sum] at h
  refine ⟨σ,fun q=>?_⟩
  calc
    _≤∑t:Q,err σ t:=single_le_sum (fun _ _=>sq_nonneg _) (mem_univ q)
    _≤∑t:Q,mean (fun σ=>err σ t):=h
    _≤∑_t:Q,(33*k:ℚ):=sum_le_sum (fun q _=>spread large fit (f q) (bound q))
    _=_:=by simp;ring

#print axioms slot_inj
#print axioms pair
#print axioms spread
#print axioms common
end Paper7.SourceFourSpread
