import Paper7.AlgebraVectorRounding
import Paper7.AlgebraBlockSpread

/-! A common choice of two physical copy indices and a binary orientation
in every genuine six-switch. The orientation law depends on those very copies. -/

namespace Paper7.PairRounding
open Finset MainAverage PairBias DrawLaw TourSampling BangCore VectorRounding
open scoped Classical BigOperators
variable {N k:ℕ} {J Q B:Type} [Fintype J] [Nonempty J] [Fintype Q] [Fintype B] [DecidableEq B]

abbrev Option (J:Type):=(J×J)×Bool

def prob (t:ℚ) (o:Bool):ℚ:=if o then (1+t)/2 else (1-t)/2

theorem prob_nonneg (t:ℚ) (bound:|t|≤1) (o:Bool):0≤prob t o:=by
  obtain ⟨l,h⟩:=abs_le.mp bound;cases o <;> simp [prob] <;> linarith

theorem total (t:ℚ):(∑o:Bool,prob t o)=1:=by rw [Fintype.sum_bool];simp [prob];ring

theorem orient (t z:ℚ):(∑o:Bool,prob t o*(bitSign o*z))=t*z:=by rw [Fintype.sum_bool];simp [prob,bitSign];ring

noncomputable def measure (β:Live N J→ℚ) (arc:Arrow (Fin N)×Arrow (Fin N)) (u:Option J):ℚ:=
  CommonBias.mu (J×J)*prob (inclination β (pair arc u.1)) u.2

def signed (c:Live N J→Bool) (arc:Arrow (Fin N)×Arrow (Fin N)) (u:Option J):ℚ:=bitSign u.2*difference c (pair arc u.1)

theorem mass (β:Live N J→ℚ) (arc:Arrow (Fin N)×Arrow (Fin N)):(∑u,measure β arc u)=1:=by
  rw [Fintype.sum_prod_type];simp only [measure,←mul_sum,total,mul_one]
  change (∑_:J×J,((Fintype.card (J×J):ℚ)⁻¹))=1
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α:=J×J)))]

omit [Nonempty J] in
theorem law (β:Live N J→ℚ) (c:Live N J→Bool) (arc:Arrow (Fin N)×Arrow (Fin N)):
    VectorRounding.expect (measure β arc) (signed c arc)=read β c arc:=by
  unfold VectorRounding.expect;rw [Fintype.sum_prod_type]
  simp only [measure,signed,mul_assoc,←mul_sum,orient]
  rw [mul_sum]
  exact CommonBias.avg (E:=J×J) (fun js=>kernel β c (pair arc js))

theorem after (β:Live N J→ℚ) (bb:∀p,|β p|≤1) (c:Q→Live N J→Bool) (arcs:B→Arrow (Fin N)×Arrow (Fin N)):
    ∃u:B→Option J,∀q,((∑b,signed (c q) (arcs b) (u b))-(∑b,read β (c q) (arcs b)))^2≤
      Fintype.card Q*Fintype.card B:=by
  let p(b:B):=measure β (arcs b)
  let z(q:Q)(b:B):=signed (c q) (arcs b)
  have pos(b:B)(x:Option J):0≤p b x:=by
    letI:Nonempty (Live N J):=⟨((arcs b).1,Classical.arbitrary J)⟩
    apply mul_nonneg (by unfold CommonBias.mu;positivity)
    exact prob_nonneg _ (inc_cap β bb _) _
  have bounded(q:Q)(b:B)(x:Option J):|z q b x|≤1:=by
    letI:Nonempty (Live N J):=⟨((arcs b).1,Classical.arbitrary J)⟩
    change |bitSign x.2*difference (c q) _|≤1
    rw [abs_mul,show |bitSign x.2|=1 by cases x.2 <;> norm_num [bitSign],one_mul]
    exact diff_cap _ _
  obtain ⟨u,h⟩:=VectorRounding.all p pos (fun b=>mass β _) z bounded
  refine ⟨u,fun q=>?_⟩
  simpa only [sum_sub_distrib,p,z,law] using h q

theorem restriction (large:8≤N) (fit:6*k≤N) (a:Arrow (Fin N)) (β:Live N J→ℚ) (bb:∀p,|β p|≤1)
    (c:Q→Live N J→Bool) (margin:Q→ℕ)
    (signal:∀q,4*(margin q:ℚ)≤k*|mean (fun e=>β e*centered (c q) e)|)
    (noise:∀q,33*Fintype.card Q*(k:ℚ)≤(margin q:ℚ)^2) (positive:∀q,2≤margin q):
    ∃σ:Equiv.Perm (Fin N),∃u:Fin k→Option J,∀q,
      (margin q:ℚ)≤|∑b,signed (c q) (split (project (BlockSpread.actual fit b) σ)) (u b)|:=by
  let f(q:Q):=sample β (c q)
  obtain ⟨σ,hσ⟩:=BlockSpread.common large fit f (fun q p=>read_cap β bb (c q) _)
  let arc(b:Fin k):=split (project (BlockSpread.actual fit b) σ)
  obtain ⟨u,hu⟩:=after β bb c arc
  refine ⟨σ,u,fun q=>?_⟩
  let D:=∑b,signed (c q) (arc b) (u b)
  let S:=∑b,read β (c q) (arc b)
  let A:ℚ:=k*mean (f q)
  let T:ℚ:=k*mean (fun e=>β e*centered (c q) e)
  have h1:(D-S)^2≤(margin q:ℚ)^2:=by
    have h:=hu q;rw [Fintype.card_fin] at h
    have kz:0≤(Fintype.card Q:ℚ)*k:=by positivity
    have le:(Fintype.card Q:ℚ)*k≤33*Fintype.card Q*k:=by linarith only [kz]
    exact h.trans (le.trans (noise q))
  have h2:(S-A)^2≤(margin q:ℚ)^2:=(hσ q).trans (noise q)
  have from_sq(x:ℚ)(h:x^2≤(margin q:ℚ)^2):|x|≤margin q:=by
    exact (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp ((sq_abs x).le.trans h)
  have kn:(k:ℚ)*6≤N:=by exact_mod_cast (by simpa [Nat.mul_comm] using fit: k*6≤N)
  have npos:(0:ℚ)<N:=by exact_mod_cast (show 0<N by omega)
  have h3:|A-T|≤margin q:=by
    dsimp only [A,T];rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have e:=mul_le_mul_of_nonneg_left (sample_cov large a β bb (c q)) (Nat.cast_nonneg (α:=ℚ) k)
    apply e.trans;rw [←mul_div_assoc]
    have small:(k:ℚ)*8/N≤2:=(div_le_iff₀ npos).mpr (by linarith)
    exact small.trans (by exact_mod_cast positive q)
  have st:4*(margin q:ℚ)≤|T|:=by dsimp [T];rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)];exact signal q
  have tri:|T|≤|D|+|D-S|+|S-A|+|A-T|:=by
    calc
      _=|((D+(S-D))+(A-S))+(T-A)|:=by ring_nf
      _≤(|D|+|S-D|)+|A-S|+|T-A|:=by
        apply (abs_add_le ..).trans;gcongr
        apply (abs_add_le ..).trans;gcongr;exact abs_add_le .. 
      _=_:=by rw [abs_sub_comm S D,abs_sub_comm A S,abs_sub_comm T A]
  change (margin q:ℚ)≤|D|
  linarith only [st,tri,from_sq _ h1,from_sq _ h2,h3]

#print axioms law
#print axioms after
#print axioms restriction
end Paper7.PairRounding
