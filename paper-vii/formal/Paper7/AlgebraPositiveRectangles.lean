import Paper7.AlgebraPositiveTours

/-! An accepting rectangle evaluated on true Hamiltonian arc sets.
Mixing a red projection with any permitted blue one forces both the
sets of red tails and red heads at a fixed central size. Hence there
are at most k!(N-k)! supported cycles in that slice of a rectangle. -/

namespace Paper7.PositiveRectangles
open Finset TourSampling
open scoped Classical BigOperators
variable {n:ℕ}
abbrev V (n:ℕ):=Fin (n+1)
abbrev Arc (n:ℕ):=V n×V n
variable (C:Arc n→Bool)

def tails (p:Cycle n) := univ.filter (fun v:V n=>C (v,p.val v)=true)
def heads (p:Cycle n) := (tails C p).map p.val.toEmbedding
def localData (a:Bool) (p:Cycle n) (e:Arc n) := decide (p.val e.1=e.2 ∧ C e=a)
def Accept (x y:Arc n→Bool) := ∃p:Cycle n,∀v,x (v,p.val v)=true ∨y (v,p.val v)=true

theorem yes (p:Cycle n) : Accept (localData C true p) (localData C false p) := by
  refine ⟨p,fun v=>?_⟩;cases e:C (v,p.val v) <;> simp [localData,e]

theorem red_size (p:Cycle n) : ((tails C p).card:ℚ)=cycleRed C p := by
  rw [cycleRed,tails,←Finset.sum_boole];apply sum_congr rfl;intro v _
  cases h:C (v,p.val v) <;> norm_num

theorem mix_tails {p q:Cycle n} (h:Accept (localData C true p) (localData C false q)) :
    tails C q⊆tails C p := by
  obtain ⟨s,ok⟩:=h
  intro v hv
  have qred: C (v,q.val v)=true:=(mem_filter.mp hv).2
  rcases ok v with hp|hq
  · have hp':p.val v=s.val v ∧ C (v,s.val v)=true:=of_decide_eq_true hp
    exact mem_filter.mpr ⟨mem_univ _,hp'.1 ▸ hp'.2⟩
  · have hq':q.val v=s.val v ∧ C (v,s.val v)=false:=of_decide_eq_true hq
    rw [hq'.1,hq'.2] at qred;contradiction

theorem mix_heads {p q:Cycle n} (h:Accept (localData C true p) (localData C false q)) :
    heads C q⊆heads C p := by
  obtain ⟨s,ok⟩:=h
  intro w hw
  obtain ⟨v,hv,ew⟩:=mem_map.mp hw
  have qq:C (v,q.val v)=true:=(mem_filter.mp hv).2
  have eq:q.val v=w:=ew
  obtain ⟨u,eu⟩:=s.val.surjective w
  rcases ok u with hr|hb
  · have pp:p.val u=s.val u ∧ C (u,s.val u)=true:=of_decide_eq_true hr
    exact mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,pp.1 ▸ pp.2⟩,pp.1.trans eu⟩
  · have bb:q.val u=s.val u ∧C (u,s.val u)=false:=of_decide_eq_true hb
    have uv:u=v:=q.val.injective (bb.1.trans (eu.trans eq.symm));subst u
    rw [bb.1,bb.2] at qq;contradiction

theorem inside (p:Cycle n) (v:V n) : v∈tails C p ↔ p.val v∈heads C p := by
  constructor
  · intro h;exact mem_map.mpr ⟨v,h,rfl⟩
  · intro h;obtain ⟨w,hw,e⟩:=mem_map.mp h;exact (p.val.injective e) ▸ hw

theorem slice_bound (s:Finset (Cycle n)) (k:ℕ)
    (sizes:∀p∈s,(tails C p).card=k)
    (rect:∀p∈s,∀q∈s,Accept (localData C true p) (localData C false q)) :
    s.card≤k.factorial*(n+1-k).factorial := by
  classical
  by_cases non:s.Nonempty
  · obtain ⟨p₀,hp₀⟩:=non
    let D:=tails C p₀
    let H:=heads C p₀
    have du (p:↥s):D=tails C p.val:=Subset.antisymm (mix_tails C (rect p.val p.property _ hp₀)) (mix_tails C (rect _ hp₀ p.val p.property))
    have hu (p:↥s):H=heads C p.val:=Subset.antisymm (mix_heads C (rect p.val p.property _ hp₀)) (mix_heads C (rect _ hp₀ p.val p.property))
    have loc (p:↥s) (v:V n):v∈D↔p.val.val v∈H:=by rw [du p,hu p];exact inside C _ _
    let a (p:↥s) : D≃H := p.val.val.subtypeEquiv (loc p)
    let b (p:↥s) : (Dᶜ:Finset (V n))≃(Hᶜ:Finset (V n)) := p.val.val.subtypeEquiv (fun v=>by simp only [mem_compl];exact not_congr (loc p v))
    let f:=fun p:↥s=>(a p,b p)
    have inj:Function.Injective f:=by
      intro p q e;apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro v
      by_cases hv:v∈D
      · exact congrArg (fun z=>((z.1: D≃H) ⟨v,hv⟩).val) e
      · exact congrArg (fun z=>((z.2:(Dᶜ:Finset (V n))≃(Hᶜ:Finset (V n))) ⟨v,mem_compl.mpr hv⟩).val) e
    have h:=Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_equiv (a ⟨_,hp₀⟩),Fintype.card_equiv (b ⟨_,hp₀⟩),Fintype.card_coe,Fintype.card_coe,Finset.card_compl] at h
    simpa only [D,sizes _ hp₀,V,Fintype.card_fin] using h
  · simp [not_nonempty_iff_eq_empty.mp non]

theorem choose_lower (a b:ℕ) : 2^min a b≤(a+b).choose a := by
  induction a generalizing b with
  | zero=>simp
  | succ a ih=>
    induction b with
    | zero=>simp
    | succ b step=>
      have u:=ih (b+1)
      have m₁:min a b≤min a (b+1):=min_le_min_left _ (Nat.le_succ _)
      have m₂:min a b≤min (a+1) b:=min_le_min_right _ (Nat.le_succ _)
      have e:(a+1+b+1).choose (a+1)=(a+(b+1)).choose a+(a+1+b).choose (a+1):=by
        rw [Nat.choose_succ_succ];congr 2; omega
      rw [show a+1+(b+1)=a+1+b+1 by omega,e,show min (a+1) (b+1)=min a b+1 by omega,pow_succ]
      have a₁:2^min a b≤(a+(b+1)).choose a:=(Nat.pow_le_pow_right (by decide) m₁).trans u
      have a₂:2^min a b≤(a+1+b).choose (a+1):=(Nat.pow_le_pow_right (by decide) m₂).trans step
      omega

theorem central_bound (s:Finset (Cycle n)) (k d:ℕ)
    (cent:d≤k ∧ d≤n+1-k) (sizes:∀p∈s,(tails C p).card=k)
    (rect:∀p∈s,∀q∈s,Accept (localData C true p) (localData C false q)) :
    2^d*s.card≤(n+1).factorial := by
  by_cases non:s.Nonempty
  · obtain ⟨p,hp⟩:=non
    have le:k≤n+1:=(sizes p hp) ▸ ((card_le_univ (tails C p)).trans_eq (Fintype.card_fin _))
    have bin:=choose_lower k (n+1-k)
    rw [Nat.add_sub_of_le le] at bin
    have h:=Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) (le_min cent.1 cent.2)).trans bin) (slice_bound C s k sizes rect)
    exact h.trans_eq (by rw [←Nat.mul_assoc,Nat.choose_mul_factorial_mul_factorial le])
  · simp [not_nonempty_iff_eq_empty.mp non]

#print axioms yes
#print axioms mix_tails
#print axioms mix_heads
#print axioms slice_bound
#print axioms choose_lower
#print axioms central_bound
end Paper7.PositiveRectangles
