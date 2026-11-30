import Paper7.GlobalTaylorDirectional
import Paper7.GlobalTaylorCircuit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The quotient-algebra evaluations agree at every truncation. Thus a
Taylor coefficient defined at its own order is unchanged at all later
orders of the same register program. -/
noncomputable section
namespace Paper7.GlobalTaylor
open SharedCircuit Polynomial Directional
open scoped Classical Polynomial
variable {I S:Type} [CommRing S] [Algebra ℚ S]

theorem Local.Exec.unique {n:ℕ} {p:Program (Gate I) n} {x:I→S} {a b:Fin n→S}
    (ea:Local.Exec x p a) (eb:Local.Exec x p b):a=b:=by
  induction ea with
  | empty=>cases eb;rfl
  | push prev g y hy ih=>
    cases eb with
    | push prev' _ z hz=>
      obtain rfl:=ih prev'
      have next:y=z:=by
        cases g with
        | add a b|sub a b|mul a b=>exact hy.trans hz.symm
        | inv a=>
          change Local.read x _ a*y=1 at hy
          change Local.read x _ a*z=1 at hz
          calc y=y*(Local.read x _ a*z):=by rw [hz,mul_one]
               _=(Local.read x _ a*y)*z:=by ring
               _=z:=by rw [hy,one_mul]
      rw [next]

theorem compatible {n:ℕ} (p:Program (Gate I) n) (good:legal 0 p) (x:I→ℚ) (i:Fin n)
    {d e:ℕ} (de:d≤e):EqCut d (series x (jet d p i)) (series x (jet e p i)):=by
  let f:ℚ[X]:=X^(d+1)
  let t:=AdjoinRoot.root f
  have vanish:t^(d+1)=0:=by change (AdjoinRoot.mk f X)^(d+1)=0;rw [←map_pow];exact AdjoinRoot.mk_self
  have small:=ray_nil x d t vanish
  have big:Vanishes e (ray x t):=fun w h=>small w (by omega)
  have eq_:=(Local.jet_exec p good _ small).unique (Local.jet_exec p good _ big)
  apply equal_cut;rw [ray_series,ray_series];exact congrFun eq_ i

def layer (n:ℕ) (j:Jet I):MvPolynomial I ℚ:=
  (if n=0 then MvPolynomial.C j.origin else 0)+total j.tail
    (fun a=>if a.1.length=n then MvPolynomial.monomial (exponent a.1) a.2 else 0)

theorem layer_value (x:I→ℚ) (n:ℕ) (j:Jet I):
    MvPolynomial.eval x (layer n j)=(series x j).coeff n:=by
  have term (u:Terms I):MvPolynomial.eval x (total u (fun a=>if a.1.length=n then MvPolynomial.monomial (exponent a.1) a.2 else 0))=(delta x u).coeff n:=by
    induction u with
    | nil=>simp [total,delta]
    | cons a u ih=>
      change MvPolynomial.eval x (_+_)=((C _*X^a.1.length)+delta x u).coeff n
      rw [map_add,coeff_add,coeff_C_mul_X_pow];apply congrArg₂ (·+·) _ ih
      by_cases h:a.1.length=n
      · simp [h,eval_word]
      · simp [h,Ne.symm h]
  rw [layer,map_add,term,series,coeff_add];congr 1
  by_cases h:n=0 <;>simp [h,Polynomial.coeff_C]

theorem layer_coefficient (α:I→₀ℕ) (j:Jet I):
    MvPolynomial.coeff α (layer α.degree j)=MvPolynomial.coeff α (polynomial j):=by
  have term (u:Terms I):MvPolynomial.coeff α (total u (fun a=>if a.1.length=α.degree then MvPolynomial.monomial (exponent a.1) a.2 else 0))=
      MvPolynomial.coeff α (total u (fun a=>MvPolynomial.monomial (exponent a.1) a.2)):=by
    induction u with
    | nil=>rfl
    | cons a u ih=>
      change MvPolynomial.coeff α ((if a.1.length=α.degree then MvPolynomial.monomial (exponent a.1) a.2 else 0)+_) = MvPolynomial.coeff α (MvPolynomial.monomial (exponent a.1) a.2+_)
      rw [MvPolynomial.coeff_add,MvPolynomial.coeff_add];apply congrArg₂ (·+·) _ ih
      by_cases h:a.1.length=α.degree
      · rw [if_pos h]
      · have diff:exponent a.1≠α:=fun e=>h ((exp_degree a.1).symm.trans (congrArg Finsupp.degree e))
        simp [h,MvPolynomial.coeff_monomial,diff]
  unfold layer polynomial;rw [MvPolynomial.coeff_add,MvPolynomial.coeff_add,term];congr 1
  by_cases h:α.degree=0
  · rw [if_pos h]
  · have nz:α≠0:=by intro eq_;simp [eq_] at h
    simp [h,MvPolynomial.coeff_C,Ne.symm nz]

theorem compatible_coeff {n:ℕ} (p:Program (Gate I) n) (good:legal 0 p) (i:Fin n) (α:I→₀ℕ) {d:ℕ} (hd:α.degree≤d):
    MvPolynomial.coeff α (polynomial (jet α.degree p i))=MvPolynomial.coeff α (polynomial (jet d p i)):=by
  rw [←layer_coefficient,←layer_coefficient]
  apply congrArg (MvPolynomial.coeff α)
  apply MvPolynomial.funext;intro x
  rw [layer_value,layer_value];exact compatible p good x i hd α.degree le_rfl

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.compatible_coeff
