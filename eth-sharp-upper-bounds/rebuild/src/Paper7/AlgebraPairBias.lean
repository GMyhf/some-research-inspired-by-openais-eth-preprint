import Paper7.AlgebraDrawLaw
import Paper7.AlgebraCommonBias
import Paper7.MainConditional

/-! The signed difference of a pair of actual copy bits, with its orientation
chosen from a common bias. Exact means and endpoint-sampling errors. -/

namespace Paper7.PairBias
open Finset MainAverage DrawLaw TourSampling AnalysisSplit
open scoped Classical BigOperators
variable {E X J:Type} [Fintype E] [Nonempty E] [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]

def bit (c:E→Bool) (e:E):ℚ:=(c e).toNat
noncomputable def centered (c:E→Bool) (e:E):ℚ:=bit c e-mean (bit c)
def inclination (β:E→ℚ) (p:E×E):ℚ:=(β p.1-β p.2)/2
def difference (c:E→Bool) (p:E×E):ℚ:=bit c p.1-bit c p.2
def kernel (β:E→ℚ) (c:E→Bool) (p:E×E):ℚ:=inclination β p*difference c p

omit [Fintype E] [Nonempty E] in
theorem inc_cap (β:E→ℚ) (b:∀e,|β e|≤1) (p:E×E):|inclination β p|≤1:=by
  have cap:|β p.1-β p.2|≤2:=(abs_sub _ _).trans (by linarith [b p.1,b p.2])
  unfold inclination;rw [abs_div];norm_num;linarith

omit [Fintype E] [Nonempty E] in
theorem diff_cap (c:E→Bool) (p:E×E):|difference c p|≤1:=by
  cases a:c p.1 <;> cases b:c p.2 <;> norm_num [difference,bit,a,b]

omit [Fintype E] [Nonempty E] in
theorem cap (β:E→ℚ) (b:∀e,|β e|≤1) (c:E→Bool) (p:E×E):|kernel β c p|≤1:=by
  rw [kernel,abs_mul];simpa using mul_le_mul (inc_cap β b p) (diff_cap c p) (abs_nonneg _) (by norm_num:(0:ℚ)≤1)

theorem marginalL (f:E→ℚ):mean (fun p:E×E=>f p.1)=mean f:=by
  rw [product];simp only [mean_const]

theorem marginalR (f:E→ℚ):mean (fun p:E×E=>f p.2)=mean f:=by
  rw [product];change mean (fun _:E=>mean f)=mean f;exact mean_const _

omit [Nonempty E] in
theorem independent (f g:E→ℚ):mean (fun p:E×E=>f p.1*g p.2)=mean f*mean g:=by
  rw [product];simp_rw [mean_scale,mul_comm _ (mean g)];rw [mean_scale,mul_comm]

theorem independent_cov (β:E→ℚ) (c:E→Bool):mean (kernel β c)=mean (fun e=>β e*centered c e):=by
  let f:=bit c
  have h:kernel β c=fun p:E×E=>(β p.1*f p.1+β p.2*f p.2-β p.1*f p.2-f p.1*β p.2)/2:=by
    funext p;unfold kernel inclination difference;dsimp [f];ring
  rw [h,mean_div,mean_sub,mean_sub,mean_add,marginalL (fun e=>β e*f e),marginalR (fun e=>β e*f e),independent,independent]
  have h':(fun e=>β e*centered c e)=fun e=>β e*f e-mean f*β e:=by funext e;unfold centered;dsimp [f];ring
  rw [h',mean_sub,mean_scale];ring

abbrev Live (N:ℕ) (J:Type):=Arrow (Fin N)×J

def pair {N:ℕ} (arcs:Arrow (Fin N)×Arrow (Fin N)) (copies:J×J):Live N J×Live N J:=
  ((arcs.1,copies.1),(arcs.2,copies.2))

noncomputable def read {N:ℕ} (β:Live N J→ℚ) (c:Live N J→Bool) (arcs:Arrow (Fin N)×Arrow (Fin N)):ℚ:=
  mean (fun js=>kernel β c (pair arcs js))

noncomputable def sample {N:ℕ} (β:Live N J→ℚ) (c:Live N J→Bool) (p:End4↪Fin N):ℚ:=read β c (split p)

theorem read_cap {N:ℕ} (β:Live N J→ℚ) (b:∀e,|β e|≤1) (c:Live N J→Bool) (arcs:Arrow (Fin N)×Arrow (Fin N)):
    |read β c arcs|≤1:=by
  letI:Nonempty (Live N J):=⟨(arcs.1,Classical.arbitrary J)⟩
  exact mean_abs _ _ (fun js=>cap β b c _)

theorem ports_cov {N:ℕ} (a:Arrow (Fin N)) (β:Live N J→ℚ) (c:Live N J→Bool):
    mean (read β c)=mean (fun e=>β e*centered c e):=by
  letI:Nonempty (Arrow (Fin N)):=⟨a⟩
  rw [←independent_cov]
  let e:=Equiv.prodProdProdComm (Arrow (Fin N)) (Arrow (Fin N)) J J
  have h:=MainConditional.mean_equiv e (kernel β c)
  rw [product] at h
  exact h

theorem sample_cov {N:ℕ} (large:8≤N) (a:Arrow (Fin N)) (β:Live N J→ℚ) (b:∀e,|β e|≤1) (c:Live N J→Bool):
    |mean (sample β c)-mean (fun e=>β e*centered c e)|≤8/N:=by
  rw [←ports_cov a];exact two large _ (read_cap β b c)

#print axioms independent_cov
#print axioms sample_cov
end Paper7.PairBias
