import Paper7.NormalBarrierTraceCounts
import Paper7.NormalBarrierAdaptive

/-! Hitting every affine hyperplane requires m+1 points. Applying this
to each fibre of an arbitrary fixed coordinate projection gives the
exact zero-path lower bound in the hidden-quotient promise model. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier Finset LinearMap
open scoped BigOperators Classical
variable {u m:ℕ}

def affine (p:Form m×F) (x:X m) := p.1 x+p.2

theorem nonzero_onto {f:Form m} (nz:f≠0) : Function.Surjective f := by
  have ex:∃y,f y≠0:=by by_contra! h;exact nz (LinearMap.ext h)
  obtain ⟨y,hy⟩:=ex
  intro b
  exact ⟨(b/f y) • y,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]⟩

theorem avoided (S:Finset (X m)) (hm:0<m) (small:S.card≤m) :
    ∃f:Form m,f≠0 ∧ ∃b:F,∀x∈S,f x≠b := by
  by_cases empty:S=∅
  · let j:Fin m:=⟨0,hm⟩
    let f:Form m:=LinearMap.proj j
    have nz:f≠0:=by
      intro e;have bad:=DFunLike.congr_fun e (fun _:Fin m=>(1:F));exact one_ne_zero bad
    exact ⟨f,nz,0,by simp [empty]⟩
  · let read (p:Form m×F) : S→F := fun i=>affine p i.val
    have high : Fintype.card (S→F)<Fintype.card (Form m×F) := by
      rw [Fintype.card_fun,Fintype.card_prod,form_card,show Fintype.card F=2 from ZMod.card 2,Fintype.card_coe,←pow_succ]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have rep:¬Function.Injective read:=fun inj=>(not_le.mpr high) (Fintype.card_le_of_injective _ inj)
    simp only [Function.Injective,not_forall,exists_prop] at rep
    obtain ⟨p,q,same,diff⟩:=rep
    obtain ⟨z,hz⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    have atx (x:X m) (hx:x∈S):p.1 x+p.2=q.1 x+q.2:=congrFun same ⟨x,hx⟩
    have different:p.1≠q.1:=by
      intro e;have v:=atx z hz;rw [e] at v;exact diff (Prod.ext e (add_left_cancel v))
    refine ⟨p.1-q.1,sub_ne_zero.mpr different,q.2-p.2+1,?_⟩
    intro x hx;have v:=atx x hx
    have fixed:p.1 x-q.1 x=q.2-p.2:=by linear_combination v
    change p.1 x-q.1 x≠q.2-p.2+1
    rw [fixed];exact fun eq=>one_ne_zero (add_left_cancel (a:=q.2-p.2) (by simpa using eq.symm))

def plane (h:X u) (f:Form m) (b:F) (x:X u×X m) : Bool := decide (x.1=h ∧ f x.2=b)

theorem blocking (Q:Finset (X u×X m)) (hm:0<m)
    (hits:∀(h:X u) (f:Form m),f≠0→∀b,∃x∈Q,plane h f b x=true) :
    2^u*(m+1)≤Q.card := by
  let slice (h:X u):=univ.filter (fun y:X m=>(h,y)∈Q)
  have each (h:X u):m+1≤(slice h).card:=by
    by_contra! miss
    obtain ⟨f,nz,b,away⟩:=avoided (slice h) hm (by omega)
    obtain ⟨⟨i,y⟩,inside,yes⟩:=hits h f nz b
    obtain ⟨rfl,eq⟩:=of_decide_eq_true yes
    exact away y (mem_filter.mpr ⟨mem_univ _,inside⟩) eq
  have sum:=sum_le_sum (s:=univ) (fun h _=>each h)
  rw [sum_const,card_univ,card_cube,nsmul_eq_mul] at sum
  have size : (∑h:X u,(slice h).card)=Q.card:=by
    simp only [slice,card_filter]
    rw [←Fintype.sum_prod_type (fun p:X u×X m=>if p∈Q then (1:ℕ) else 0)]
    simp
  exact sum.trans_eq size

abbrev pointRead {A:Type} (a:A) (f:A→Bool) := f a

theorem zero_path (P:Adaptive.Algorithm (X u×X m) Bool) (hm:0<m)
    (zero:Adaptive.evaluate pointRead (fun _=>false) P=false)
    (yes:∀(h:X u) (f:Form m),f≠0→∀b,Adaptive.evaluate pointRead (plane h f b) P=true) :
    2^u*(m+1)≤(Adaptive.path pointRead (fun _=>false) P).length := by
  let p:=Adaptive.path pointRead (fun _=>false) P
  apply (blocking p.toFinset hm _).trans (List.toFinset_card_le p)
  intro h f nz b
  by_contra! miss
  have same:=Adaptive.same pointRead P (fun _=>false) (plane h f b) (fun q hq=>by
    have off:=miss q (List.mem_toFinset.mpr hq)
    change false=plane h f b q;cases e:plane h f b q <;> simp_all)
  rw [zero,yes h f nz b] at same;contradiction

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.zero_path
