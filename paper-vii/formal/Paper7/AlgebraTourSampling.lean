import Paper7.AlgebraSourceSeating
import Paper7.MainLayoutAverage
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-! Uniform relabeling of a real Hamiltonian cycle. Projecting the
random permutation to specified distinct slots is uniformly distributed
on all injections of those slots. Four distinct slots have almost
the independent law of a pair of ordered arcs. -/

namespace Paper7.TourSampling
open Finset MainAverage Function
open scoped Classical BigOperators

variable {A V:Type} [Fintype A] [Fintype V]

def project (a:A↪V) (σ:Equiv.Perm V) := a.trans σ.toEmbedding

noncomputable def fiberSwap (a b c:A↪V) : {σ:Equiv.Perm V //project a σ=b} ≃ {σ:Equiv.Perm V //project a σ=c} := by
  let h:=SourceSeats.complete (Equiv.refl _) b c
  have go (i:A):h (b i)=c i:=SourceSeats.prescribed (Equiv.refl _) b c i
  refine {toFun:=fun σ=>⟨σ.val.trans h,?_⟩
          invFun:=fun τ=>⟨τ.val.trans h.symm,?_⟩
          left_inv:=fun _=>Subtype.ext (Equiv.ext (fun _=>h.symm_apply_apply _))
          right_inv:=fun _=>Subtype.ext (Equiv.ext (fun _=>h.apply_symm_apply _))}
  · ext i
    have e:=Embedding.ext_iff.mp σ.property i
    change h (σ.val (a i))=c i
    exact (congrArg h e).trans (go i)
  · ext i
    have e:=Embedding.ext_iff.mp τ.property i
    change h.symm (τ.val (a i))=b i
    rw [show τ.val (a i)=c i from e,←go,h.symm_apply_apply]

theorem uniform [DecidableEq A] [DecidableEq V] (a:A↪V) (f:(A↪V)→ℚ) : mean (fun σ:Equiv.Perm V=>f (project a σ))=mean f := by
  classical
  let F:=project a
  let t:=Fintype.card {σ:Equiv.Perm V //F σ=a}
  have card (b:A↪V):Fintype.card {σ:Equiv.Perm V //F σ=b}=t:=Fintype.card_congr (fiberSwap a b a)
  have tot:Fintype.card (Equiv.Perm V)=Fintype.card (A↪V)*t := by
    rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv F),Fintype.card_sigma]
    simp [card]
  have sum:(∑σ:Equiv.Perm V,f (F σ))=∑b:A↪V,(t:ℚ)*f b := by
    rw [←(Equiv.sigmaFiberEquiv F).sum_comp (fun σ=>f (F σ)),Fintype.sum_sigma]
    apply sum_congr rfl;intro b _
    change (∑σ:{σ //F σ=b},f (F σ.val))=_
    simp only [show ∀v:{σ:Equiv.Perm V //F σ=b},f (F v.val)=f b from fun v=>congrArg f v.property,sum_const,card_univ,nsmul_eq_mul,card]
  have pt:0<t:=Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,rfl⟩⟩
  have nz:(t:ℚ)≠0:=by exact_mod_cast pt.ne'
  change (∑σ,f (F σ))/Fintype.card (Equiv.Perm V)=(∑b,f b)/Fintype.card (A↪V)
  rw [sum,tot,←mul_sum,Nat.cast_mul,mul_comm (t:ℚ) _,mul_div_mul_right _ _ nz]

abbrev Arrow (V:Type) := Bool↪V
abbrev Four (V:Type) := (Bool⊕Bool)↪V

def separate (p:Four V) : Arrow V×Arrow V :=
  (Embedding.inl.trans p,Embedding.inr.trans p)

omit [Fintype V] in
theorem separate_inj : Injective (separate (V:=V)) := by
  intro p q h
  ext i;cases i with
  | inl b=>exact congrArg (fun e:Arrow V×Arrow V=>e.1 b) h
  | inr b=>exact congrArg (fun e:Arrow V×Arrow V=>e.2 b) h

theorem mass_independent (f:Arrow V→ℚ) (pos:∀e,0≤f e) :
    (∑p:Four V,f (separate p).1*f (separate p).2)≤(∑e:Arrow V,f e)^2 := by
  let e:Four V↪Arrow V×Arrow V:=⟨separate,separate_inj⟩
  calc
    _=∑q∈univ.map e,f q.1*f q.2 := (sum_map _ _ _).symm
    _≤∑q:Arrow V×Arrow V,f q.1*f q.2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _=>mul_nonneg (pos _) (pos _))
    _=_ := by rw [Fintype.sum_prod_type,pow_two,sum_mul];simp_rw [mul_sum]

theorem cardinal_slack {N:ℕ} (large:8≤N) :
    N*(Fintype.card (Arrow (Fin N)))^2≤(N+16)*Fintype.card (Four (Fin N)) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le large
  simp only [Arrow,Four,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  change (8+n)*((8+n).descFactorial 2)^2≤(8+n+16)*(8+n).descFactorial 4
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  rw [show 8+n-1=7+n by omega,show 8+n-2=6+n by omega,show 8+n-3=5+n by omega]
  ring_nf;omega

theorem pair_upper {N:ℕ} (large:8≤N) (f:Arrow (Fin N)→ℚ) (pos:∀e,0≤f e) (cap:∀e,f e≤1) :
    mean (fun p:Four (Fin N)=>f (separate p).1*f (separate p).2)≤(mean f)^2+16/N := by
  classical
  let V:=Fin N
  let A:=Fintype.card (Arrow V)
  let B:=Fintype.card (Four V)
  have a0:0<A:=by simp only [A,V,Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin];exact Nat.descFactorial_pos.mpr (by omega)
  have b0:0<B:=by simp only [B,V,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin];exact Nat.descFactorial_pos.mpr (by omega)
  letI : Nonempty (Arrow V):=Fintype.card_pos_iff.mp a0
  have npos:(0:ℚ)<N:=by exact_mod_cast (show 0<N by omega)
  have bp:(0:ℚ)<B:=by exact_mod_cast b0
  have ap:(0:ℚ)<A:=by exact_mod_cast a0
  have fl:mean f≤1:= (mean_mono cap).trans_eq (mean_const 1)
  have flo:0≤mean f:= (mean_const (Ω:=Arrow V) 0).symm.le.trans (mean_mono pos)
  have square:(mean f)^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr fl) (show 0≤mean f+1 by linarith)]
  have mass:(∑e,f e)=mean f*A:=by unfold mean;exact (div_mul_cancel₀ _ ap.ne').symm
  have card:(N:ℚ)*A^2≤(N+16)*B:=by exact_mod_cast cardinal_slack large
  have num:=mass_independent f pos
  rw [mass,mul_pow] at num
  have mid:(mean f)^2*A^2≤((mean f)^2+16/N)*B := by
    have t1:=mul_le_mul_of_nonneg_left card (sq_nonneg (mean f))
    have t2:=mul_le_mul_of_nonneg_right square bp.le
    field_simp [npos.ne'];nlinarith only [t1,t2]
  exact (div_le_iff₀ bp).mpr (num.trans mid)

#print axioms uniform
#print axioms mass_independent
#print axioms cardinal_slack
#print axioms pair_upper
end Paper7.TourSampling
