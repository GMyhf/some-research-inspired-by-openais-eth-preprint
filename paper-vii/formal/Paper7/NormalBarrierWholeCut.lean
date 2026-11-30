import Paper7.NormalBarrierRankBox

/-! The two side-local quadratic parities cost at most two scalar
summands. The complete graph table thus lies within two of the exact
rank-r inner-product minimum, including after genuine denominator
clearance at widened precision. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped Matrix BigOperators
open DNNF Crossing Fourier QuadraticVerifier Filtered
variable {V:Type} [LinearOrder V] [Fintype V]

def fullTable (G:Graph V) (S:Finset V) (p g:ℕ) :
    Matrix (Cube S) (Cube ↥(Sᶜ:Finset V)) (ZMod (2^(p+g))) :=
  Matrix.of fun x y => scaled p g (quadratic G (asBool ((split S).symm (x,y))))

theorem true_bit (G:Graph V) (S:Finset V) (p g:ℕ) (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) :
    fullTable G S p g x y=(2:ZMod (2^(p+g)))^g*(graphBit G (asBool ((split S).symm (x,y))):ℤ) := by
  simp only [fullTable,Matrix.of_apply,scaled,canon,graphBit,←cast_hits,ZMod.natCast_eq_zero_iff_even]

theorem full_form (G:Graph V) (S:Finset V) (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) :
    quadratic G (asBool ((split S).symm (x,y)))=localQ (graphMatrix G) S x+
      localQ (graphMatrix G) Sᶜ y+Fourier.dot y (crossMap (graphMatrix G) S x) := by
  rw [←real_form,form_cut (graphMatrix G) S ((split S).symm (x,y))]
  have id := (split S).apply_symm_apply (x,y)
  have l := congrArg Prod.fst id; have r := congrArg Prod.snd id
  change (fun a:S => (split S).symm (x,y) a.val)=x at l
  change (fun b:↥(Sᶜ:Finset V) => (split S).symm (x,y) b.val)=y at r
  rw [l]; simp only [r]

theorem xor_canon (a b c:F) :
    canon (a+b+c)=phase a*canon c*phase b+canon a+phase a*canon b := by decide +revert

theorem scaled_xor (p g:ℕ) (a b c:F) :
    scaled p g (a+b+c)=(phase a:ZMod (2^(p+g)))*scaled p g c*(phase b:ZMod (2^(p+g)))+
      scaled p g a+(phase a:ZMod (2^(p+g)))*scaled p g b := by
  simp only [scaled,xor_canon,Int.cast_add,Int.cast_mul]; ring

theorem corrections {R I K:Type*} [CommRing R] (M N:Matrix I K R) (w:ℕ)
    (a l u:I→R) (b v:K→R) (f:Factors N w)
    (eq:∀i k,M i k=a i*N i k*b k+l i+u i*v k) : Factors M (w+2) := by
  let correction : Matrix I K R := Matrix.of fun i k => l i+u i*v k
  have two : Factors correction 2 := by
    refine ⟨fun i j => if j=0 then l i else u i,fun j k => if j=0 then 1 else v k,?_⟩
    ext i k
    simp [correction,Matrix.mul_apply,Fin.sum_univ_two]
  have h := factor_add (factor_mask f a b) two
  apply Eq.mp _ h
  congr 1
  ext i k
  simp only [correction,Matrix.add_apply,Matrix.of_apply,eq,add_assoc]

theorem full_bounds (G:Graph V) (S:Finset V) (p g:ℕ) (hp:0<p) :
    Factors (fullTable G S p g) (budget (rank (crossMap (graphMatrix G) S)) p+2) ∧
      ∀w,Factors (fullTable G S p g) w→budget (rank (crossMap (graphMatrix G) S)) p≤w+2 := by
  let M := crossMap (graphMatrix G) S
  let a := localQ (graphMatrix G) S
  let b := localQ (graphMatrix G) Sᶜ
  let c (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) := Fourier.dot y (M x)
  let R := ZMod (2^(p+g))
  let s (x:F) : R := phase x
  have form (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) : fullTable G S p g x y=scaled p g (a x+b y+c x y) := by
    rw [fullTable,Matrix.of_apply,full_form]
  have forward (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) : fullTable G S p g x y=
      s (a x)*crossTable M p g x y*s (b y)+scaled p g (a x)+s (a x)*scaled p g (b y) := by
    rw [form]; exact scaled_xor p g _ _ _
  have backward (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) : crossTable M p g x y=
      s (a x)*fullTable G S p g x y*s (b y)+scaled p g (a x)+s (a x)*scaled p g (b y) := by
    rw [form]
    have cancel (u v t:F) : u+v+(u+v+t)=t := by decide +revert
    exact (congrArg (scaled p g) (cancel (a x) (b y) (c x y))).symm.trans (scaled_xor p g _ _ _)
  have least := cross_least M p g hp
  exact ⟨corrections _ _ _ _ _ _ _ _ least.1 forward,
    fun w h => least.2 (corrections _ _ w _ _ _ _ _ h backward)⟩

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.full_bounds
