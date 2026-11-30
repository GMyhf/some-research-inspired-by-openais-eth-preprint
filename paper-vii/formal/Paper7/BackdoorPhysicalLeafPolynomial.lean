import Paper7.BackdoorCountNormalize
import Paper7.QuadraticVerifierPhysicalGateCoefficients

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource
open RankReduction SelectedInterpolation

def Upper (q:Poly n):Prop:=∀i j:Fin n,j ≤ i → q.q i j=0
theorem constant_upper (c:F):Upper (constant (n:=n) c):=by intro i j _;simp [constant]
theorem added {p q:Poly n} (hp:Upper p) (hq:Upper q):Upper (plus p q):=by
  intro i j le_;simp [plus,hp i j le_,hq i j le_]

theorem from_upper (a:List (Fin n)) (sorted:a.Pairwise (·<·)):Upper (fromList a):=by
  rcases a with _|⟨a,tail⟩
  · exact constant_upper 1
  rcases tail with _|⟨b,tail⟩
  · intro i j _;simp [fromList,Poly.addProduct,constant,coordinate]
  rcases tail with _|⟨k,tail⟩
  · have strict:a<b:=(List.pairwise_cons.mp sorted).1 b (by simp)
    intro i j le_;by_cases left_:a=i
    · subst i;have right_:b≠j:=fun eq=>not_lt_of_ge (eq.symm ▸ le_) strict
      simp [fromList,Poly.addProduct,constant,coordinate,right_]
    · simp [fromList,Poly.addProduct,constant,coordinate,left_]
  · exact constant_upper 0

theorem compact_upper (B z:Support n) (us:List (Support n)):Upper (compactRow B z us):=by
  induction us with
  | nil=>exact constant_upper 0
  | cons u rest ih=>
    apply added _ ih;unfold compactTerm;split
    · exact from_upper _ (Finset.sort_sorted_lt _)
    · exact constant_upper 0

theorem eta (p:Poly n):poly p.c p.l p.q=p:=by
  cases p with
  | mk c l q=>
    apply Poly.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
    · apply Vector.ext;intro i hi;simp only [Vector.getElem_ofFn];rfl
    · apply Vector.ext;intro i hi;apply Vector.ext;intro j hj;simp only [Vector.getElem_ofFn];rfl

theorem normalized (p:Poly n) (u:Upper p):SelectedInterpolation.normalize p=p:=by
  calc
    SelectedInterpolation.normalize p=poly p.c p.l p.q:=by
      unfold SelectedInterpolation.normalize
      congr 1
      · funext i;rw [u i i (le_refl _),add_zero]
      · funext i j;by_cases h:i<j
        · rw [if_pos h,u j i h.le,add_zero]
        · rw [if_neg h,u i j (le_of_not_gt h)]
    _=p:=eta p

/-- The sampler yields the exact coefficient record used by Gaussian reduction.
It uses the unmodified sparse equation with a pinned Boolean input. -/
theorem canonical (B z:Support n) (us:List (Support n)) (hz:z⊆B) (small:∀U∈us,(U\B).card≤2):
    sample (fun y=>sparseEval us (merge B z y))=compactRow B z us:=by
  have fn:(fun y=>sparseEval us (merge B z y))=(compactRow B z us).eval:=by
    funext y;let x:=merge B z y
    have eq:=(compactRow_eval B z us small x).trans (leafRow_eval B z us small x (merge_fixed B z hz y))
    simpa only [x,gather_merge] using eq.symm
  rw [fn,sample_quadratic,normalized _ (compact_upper B z us)]

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.canonical
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.compact_upper
