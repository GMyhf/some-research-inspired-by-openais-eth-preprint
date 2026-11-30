import Paper7.AlgebraWordMoments
import Paper7.AlgebraTourSampling

/-! Exact comparison of a uniformly sampled injection and two independent
endpoint samples. The slack is computed by counting the omitted injections. -/

namespace Paper7.DrawLaw
open Finset MainAverage Function TourSampling
open scoped Classical BigOperators
variable {U S X Y A B V:Type} [Fintype U] [Fintype S] [Fintype X] [Fintype Y]

theorem product (f:X×Y→ℚ):mean f=mean (fun x=>mean (fun y=>f (x,y))):=by
  unfold mean;rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div];ring

theorem mean_abs [Nonempty S] (f:S→ℚ) (L:ℚ) (bound:∀s,|f s|≤L):|mean f|≤L:=by
  apply abs_le.mpr;constructor
  · exact (mean_const (Ω:=S) (-L)).symm.le.trans (mean_mono (fun s=>(abs_le.mp (bound s)).1))
  · exact (mean_mono (fun s=>(abs_le.mp (bound s)).2)).trans_eq (mean_const L)

theorem conditional [Nonempty U] [Nonempty S] (π:U↪S) (g:S→ℚ) (bound:∀s,|g s|≤1):
    |mean (fun u=>g (π u))-mean g|≤2*(1-(Fintype.card U:ℚ)/Fintype.card S):=by
  classical
  let W:=univ.map π
  let m:=mean (fun u=>g (π u))
  have mcap:|m|≤1:=mean_abs _ _ (fun u=>bound _)
  have up:(Fintype.card U:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have sp:(0:ℚ)<Fintype.card S:=by exact_mod_cast Fintype.card_pos
  have zero:(∑s∈W,(m-g s))=0:=by
    simp only [W,sum_map,sum_sub_distrib,sum_const,card_map,card_univ,nsmul_eq_mul,m,mean]
    field_simp [up];ring
  have sumSob:(∑s:S,(m-g s))=∑s∈univ\W,(m-g s):=by
    rw [←sum_sdiff (s₁:=W) (s₂:=univ) (subset_univ W),zero,add_zero]
  have num:|∑s:S,(m-g s)|≤2*(Fintype.card S-Fintype.card U:ℚ):=by
    rw [sumSob]
    calc
      _≤∑s∈univ\W,|m-g s|:=abs_sum_le_sum_abs _ _
      _≤∑_s∈univ\W,(2:ℚ):=sum_le_sum (fun s _=>(abs_sub _ _).trans (by linarith [bound s,mcap]))
      _=_:=by
        simp only [sum_const,card_sdiff_of_subset (subset_univ W),card_univ,W,card_map,nsmul_eq_mul]
        rw [Nat.cast_sub (Fintype.card_le_of_injective π π.injective)];ring
  change |m-mean g|≤_
  rw [←mean_const (Ω:=S) m,←mean_sub,mean,abs_div,abs_of_pos sp]
  apply (div_le_iff₀ sp).mpr
  calc
    _≤2*(Fintype.card S-Fintype.card U:ℚ):=num
    _=_:=by field_simp

def split (z:(A⊕B)↪V):(A↪V)×(B↪V):=(Embedding.inl.trans z,Embedding.inr.trans z)

def inclusion:(A⊕B↪V)↪((A↪V)×(B↪V)) where
  toFun:=split
  inj' :=by intro a b h;ext i;cases i with
            | inl i=>exact congrArg (fun x:(A↪V)×(B↪V)=>x.1 i) h
            | inr j=>exact congrArg (fun x:(A↪V)×(B↪V)=>x.2 j) h

abbrev End4:=Bool⊕Bool
abbrev End8:=End4⊕End4

private theorem slack2 {N:ℕ} (large:8≤N):
   N*((N.descFactorial 2)^2-N.descFactorial 4)≤4*(N.descFactorial 2)^2:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le large
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  rw [show 8+n-1=7+n by omega,show 8+n-2=6+n by omega,show 8+n-3=5+n by omega]
  rw [Nat.mul_sub];ring_nf;omega

private theorem slack4 {N:ℕ} (large:8≤N):
   N*((N.descFactorial 4)^2-N.descFactorial 8)≤16*(N.descFactorial 4)^2:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le large
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  rw [show 8+n-1=7+n by omega,show 8+n-2=6+n by omega,show 8+n-3=5+n by omega,
      show 8+n-4=4+n by omega,show 8+n-5=3+n by omega,show 8+n-6=2+n by omega,show 8+n-7=1+n by omega]
  rw [Nat.mul_sub];ring_nf;omega

private theorem compare [Fintype A] [DecidableEq A] {N:ℕ} (npos:0<N) (enough:2*Fintype.card A≤N)
    (D:ℕ) (slack:N*((N.descFactorial (Fintype.card A))^2-N.descFactorial (2*Fintype.card A))≤D*(N.descFactorial (Fintype.card A))^2)
    (g:(A↪Fin N)×(A↪Fin N)→ℚ) (bound:∀s,|g s|≤1):
    |mean (fun p:(A⊕A↪Fin N)=>g (split p))-mean g|≤2*D/N:=by
  classical
  let t:=Fintype.card ((A↪Fin N)×(A↪Fin N))
  let b:=Fintype.card ((A⊕A)↪Fin N)
  have tc:t=(N.descFactorial (Fintype.card A))^2:=by simp [t,Fintype.card_embedding_eq,pow_two]
  have bc:b=N.descFactorial (2*Fintype.card A):=by simp [b,Fintype.card_embedding_eq,two_mul]
  have hb:0<b:=by rw [bc];exact Nat.descFactorial_pos.mpr enough
  have ht:b≤t:=Fintype.card_le_of_injective (inclusion (A:=A) (B:=A) (V:=Fin N)) inclusion.injective
  letI:Nonempty ((A⊕A)↪Fin N):=Fintype.card_pos_iff.mp hb
  letI:Nonempty ((A↪Fin N)×(A↪Fin N)):=Fintype.card_pos_iff.mp (hb.trans_le ht)
  have npos':(0:ℚ)<N:=by exact_mod_cast npos
  have tpos:(0:ℚ)<t:=by exact_mod_cast hb.trans_le ht
  rw [←tc,←bc] at slack
  have rslack:(N:ℚ)*(t-b)≤D*t:=by simpa only [Nat.cast_mul,Nat.cast_sub ht] using (show (↑(N*(t-b)):ℚ)≤↑(D*t) by exact_mod_cast slack)
  apply (conditional (inclusion (A:=A) (B:=A)) g bound).trans
  change 2*(1-(b:ℚ)/t)≤2*D/N
  field_simp [npos'.ne',tpos.ne'];nlinarith only [rslack]

theorem two {N:ℕ} (large:8≤N) (g:(Bool↪Fin N)×(Bool↪Fin N)→ℚ) (bound:∀s,|g s|≤1):
    |mean (fun p:End4↪Fin N=>g (split p))-mean g|≤8/N:=by
  have h:=compare (A:=Bool) (N:=N) (by omega) (by simp;omega) 4 (by simpa using slack2 large) g bound
  convert h using 1; norm_num

theorem four {N:ℕ} (large:8≤N) (g:(End4↪Fin N)×(End4↪Fin N)→ℚ) (bound:∀s,|g s|≤1):
    |mean (fun p:End8↪Fin N=>g (split p))-mean g|≤32/N:=by
  have h:=compare (A:=End4) (N:=N) (by omega) (by simp [End4];omega) 16 (by simpa [End4] using slack4 large) g bound
  convert h using 1; norm_num

#print axioms conditional
#print axioms two
#print axioms four
end Paper7.DrawLaw
