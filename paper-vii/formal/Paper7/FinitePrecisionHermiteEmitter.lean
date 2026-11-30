import Paper7.FinitePrecisionDenseHermite

/-! Generate the heterogeneous row from its actual signed *integer*
node list and local counts, with no interpolating rational as input. -/

namespace Paper7.HermiteEmitter

open Polynomial Finset Expr
open scoped Polynomial BigOperators

namespace Expr

def product : (m:ℕ)→(Fin m→Expr)→Expr
  | 0,_=>.value 1
  | m+1,f=>.mul (f 0) (product m (fun i=>f i.succ))

def total : (m:ℕ)→(Fin m→Expr)→Expr
  | 0,_=>.value 0
  | m+1,f=>.add (f 0) (total m (fun i=>f i.succ))

@[simp] theorem poly_product (m:ℕ) (f:Fin m→Expr) : (product m f).poly=∏i,(f i).poly := by
  induction m with
  | zero=>simp [product,poly]
  | succ m ih=>rw [product,poly,ih,Fin.prod_univ_succ]

@[simp] theorem poly_total (m:ℕ) (f:Fin m→Expr) : (total m f).poly=∑i,(f i).poly := by
  induction m with
  | zero=>simp [total,poly]
  | succ m ih=>rw [total,poly,ih,Fin.sum_univ_succ]

theorem count_product (m:ℕ) (f:Fin m→Expr) (H:ℕ) (hh:∀i,(f i).nodes≤H) :
    (product m f).nodes≤1+m*(H+1) := by
  induction m with
  | zero=>simp [product,nodes]
  | succ m ih=>have ht:=ih (fun i=>f i.succ) (fun i=>hh i.succ);have h0:=hh 0
               rw [product,nodes,Nat.succ_mul];omega

theorem count_total (m:ℕ) (f:Fin m→Expr) (H:ℕ) (hh:∀i,(f i).nodes≤H) :
    (total m f).nodes≤1+m*(H+1) := by
  induction m with
  | zero=>simp [total,nodes]
  | succ m ih=>have ht:=ih (fun i=>f i.succ) (fun i=>hh i.succ);have h0:=hh 0
               rw [total,nodes,Nat.succ_mul];omega

end Expr

variable {Q:ℕ} (x:Fin Q→ℤ) (n:Fin Q→ℕ) (i:Fin Q)

def nodalExpr (Y:Expr) := product Q (fun h=>if h=i then .value 1 else (Expr.sub Y (.value (x h))).power (n h))
def denExpr := nodalExpr x n i (.value (x i))
def around := nodalExpr x n i (.add (.value (x i)) .symbol)
def delta := Expr.sub (denExpr x n i) (around x n i)
def sumExpr := total (n i) (fun q=>.mul ((denExpr x n i).power (n i-q.val)) ((delta x n i).power q.val))
def localExpr (j:ℕ) := Expr.mul (Expr.symbol.power j) (sumExpr x n i)

def horner (a:ℕ→ℤ) (v:ℤ) : ℕ→ℕ→ℤ
  | 0,_=>0
  | m+1,b=>a b+v*horner a v m (b+1)

theorem horner_spec (a:ℕ→ℤ) (v:ℤ) (m b:ℕ) :
    horner a v m b = ∑j∈range m,a (b+j)*v^j := by
  induction m generalizing b with
  | zero=>simp [horner]
  | succ m ih=>
    rw [horner,ih,sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1;apply sum_congr rfl;intro j _
    rw [pow_succ,show b+(j+1)=b+1+j by omega];ring

/-- The public binary fraction can be emitted in unreduced form. The
denominator is nonzero for distinct nodes; its sign is preserved. -/
def emit (j:ℕ) : ℤ×ℤ :=
  let D:=(denExpr x n i).scalar 0
  let A:=(nodalExpr x n i (.value 0)).scalar 0
  let co:=(localExpr x n i j).dense (n i)
  (A*horner (get co) (-(x i)) (n i) 0,D^(n i+1))

theorem nodal_poly (Y:Expr) : (nodalExpr x n i Y).poly=(HermiteInteger.nodal x n i).comp Y.poly := by
  classical
  rw [nodalExpr,poly_product,HermiteInteger.nodal,Polynomial.prod_comp]
  rw [←Finset.mul_prod_erase univ (fun h=>((if h=i then Expr.value 1 else (Expr.sub Y (.value (x h))).power (n h))).poly) (mem_univ i)]
  simp only [if_true,poly,map_one,one_mul]
  apply prod_congr rfl;intro h hh
  rw [if_neg (mem_erase.mp hh).1,poly_power,poly,pow_comp,sub_comp,X_comp,C_comp];rfl

theorem den_poly : (denExpr x n i).poly=C (HermiteInteger.den x n i) := by
  rw [denExpr,nodal_poly,poly,comp_C,HermiteInteger.nodal,eval_prod,HermiteInteger.den]
  simp

theorem around_poly : (around x n i).poly=HermiteInteger.centered x n i := by rw [around,nodal_poly];rfl

theorem sum_poly : (sumExpr x n i).poly=HermiteInteger.integerSum x n i := by
  rw [sumExpr,poly_total,HermiteInteger.integerSum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl;intro q _
  simp only [poly,poly_power,den_poly,delta,around_poly,HermiteInteger.errorPoly,map_pow]

theorem emit_pair (j:ℕ) : emit x n i j=(HermiteInteger.numerator x n i j,HermiteInteger.denominator x n i) := by
  have localP : (localExpr x n i j).poly=X^j*HermiteInteger.integerSum x n i:=by
    rw [localExpr,poly,poly_power,poly,sum_poly]
  have hz : (nodalExpr x n i (.value 0)).scalar 0=(HermiteInteger.nodal x n i).eval 0:=by
    rw [scalar_spec,nodal_poly,poly,map_zero,eval_comp,eval_zero]
  rw [emit,hz,scalar_spec,den_poly,eval_C,horner_spec]
  simp only [zero_add]
  change (_,_)=((HermiteInteger.nodal x n i).eval 0 * _,_)
  refine Prod.ext ?_ rfl
  apply congrArg ((HermiteInteger.nodal x n i).eval 0*·)
  exact (low_eval _ _ _).trans (congrArg (fun P:ℤ[X]=>(NativeBasis.cut (n i) P).eval (-x i)) localP)

theorem certified (hx:Function.Injective x) (j:Fin (n i)) :
    (emit x n i j.val).2≠0 ∧ NativeHermite.weight (HermiteInteger.nodes x) (HermiteInteger.injective x hx) n i j=
      ((emit x n i j.val).1:ℚ)/(emit x n i j.val).2 := by
  rw [emit_pair];exact ⟨pow_ne_zero _ (HermiteInteger.den_nonzero x n hx i),HermiteInteger.clear_weight x n hx i j⟩

#print axioms emit_pair
#print axioms certified

end Paper7.HermiteEmitter
