import Paper7.ArithmeticCompilation
import Paper7.HomogeneousCompilation
import Mathlib.Algebra.Order.Field.Basic

/-! The canonical positive and negative polynomial at every register of
the given signed shared arithmetic DAG, before any cancellations. -/
namespace Paper7.PermissionSignedParts
open SharedCircuit ArithmeticCompilation MvPolynomial Finset
open scoped Classical
noncomputable section
variable {I K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev P (I K:Type)[CommSemiring K]:=MvPolynomial I K

def update {n:ℕ}(g:ArithGate I K n)(old:Fin n→Bool→P I K)(h:Bool):P I K:=
  match g with
  | .input i=>if h then 0 else X i
  | .constant c=>C (if h then max (-c) 0 else max c 0)
  | .add i j=>old i h+old j h
  | .sub i j=>old i h+old j (!h)
  | .mul i j=>old i false*old j h+old i true*old j (!h)
  | .oneMinus i=>(if h then 0 else 1)+old i (!h)

def parts {n:ℕ}(p:Program (ArithGate I K) n):Fin n→Bool→P I K:=p.run (fun g v=>update g v)

theorem scalar (c:K):max c 0-max (-c) 0=c:=by
  by_cases h:0≤c
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · have hc:c≤0:=le_of_not_ge h
    rw [max_eq_right hc,max_eq_left (neg_nonneg.mpr hc),zero_sub,neg_neg]

theorem difference {n:ℕ}(p:Program (ArithGate I K) n)(i:Fin n):
    parts p i false-parts p i true=p.formal.values X i:=by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun j=>ih j) i
    change update g (parts p) false-update g (parts p) true=
      ArithGate.interpret X (g.mapConstants C) (p.formal.values X)
    cases g with
    | input j=>simp [update,ArithGate.mapConstants,ArithGate.interpret]
    | constant c=>simpa only [update,Bool.false_eq_true,if_false,if_true,ArithGate.mapConstants,ArithGate.interpret,map_sub]
                      using congrArg (C:K→P I K) (scalar c)
    | add j k=>simp only [update,ArithGate.mapConstants,ArithGate.interpret,←ih];ring
    | sub j k=>simp only [update,ArithGate.mapConstants,ArithGate.interpret,Bool.not_false,Bool.not_true,←ih];ring
    | mul j k=>simp only [update,ArithGate.mapConstants,ArithGate.interpret,Bool.not_false,Bool.not_true,←ih];ring
    | oneMinus j=>simp only [update,ArithGate.mapConstants,ArithGate.interpret,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,←ih];ring

def Nonneg (p:P I K):Prop:=∀m,0≤p.coeff m

omit [IsStrictOrderedRing K] in
theorem nonnegC (c:K)(pos:0≤c):Nonneg (C c:P I K):=by
  intro d;rw [coeff_C];split <;> simp_all

theorem nonnegX (i:I):Nonneg (X i:P I K):=by intro d;rw [coeff_X'];split <;> simp

theorem nonneg_add {p q:P I K}(hp:Nonneg p)(hq:Nonneg q):Nonneg (p+q):=by intro m;rw [coeff_add];exact add_nonneg (hp m) (hq m)

theorem nonneg_mul {p q:P I K}(hp:Nonneg p)(hq:Nonneg q):Nonneg (p*q):=by
  intro m;rw [coeff_mul];exact sum_nonneg (fun a _=>mul_nonneg (hp _) (hq _))

theorem coefficients {n:ℕ}(p:Program (ArithGate I K) n)(i:Fin n)(h:Bool):
    Nonneg (parts p i h):=by
  induction p generalizing h with
  | empty=>exact i.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun j=>ih j h) i
    change Nonneg (update g (parts p) h)
    have z:Nonneg (0:P I K):=by intro m;simp
    have one:Nonneg (1:P I K):=by intro m;rw [coeff_one];split <;> simp
    cases g with
    | input j=>cases h;exact nonnegX j;exact z
    | constant c=>cases h <;> exact nonnegC _ (le_max_right _ _)
    | add j k=>exact nonneg_add (ih j h) (ih k h)
    | sub j k=>exact nonneg_add (ih j h) (ih k (!h))
    | mul j k=>exact nonneg_add (nonneg_mul (ih j false) (ih k h)) (nonneg_mul (ih j true) (ih k (!h)))
    | oneMinus j=>apply nonneg_add _ (ih j (!h));cases h;exact one;exact z

#print axioms difference
#print axioms coefficients
end
end Paper7.PermissionSignedParts
