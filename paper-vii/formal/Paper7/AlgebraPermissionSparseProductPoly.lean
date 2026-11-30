import Paper7.AlgebraPermissionSparseTensor
import Paper7.AlgebraPermissionSparseDegree

/-! A polynomial on independent scalar parameters is a finite sum of
separated ordinary polynomials. Bounded individual degrees give its explicit
tensor Newton expansion on arbitrary attained coordinate sets. -/
namespace Paper7.SparseProductPoly
open Finset Polynomial SparseOrdering SparseTensor SparseRadix
variable {R I:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I]

structure Poly (R I:Type) [CommRing R] where
  Terms:Type
  finite:Fintype Terms
  scalar:Terms→R
  atom:Terms→I→R[X]
attribute [instance] Poly.finite

noncomputable def eval (P:Poly R I) (x:I→R):R:=∑t,P.scalar t*∏i,(P.atom t i).eval (x i)
noncomputable def scalar (z:R):Poly R I:=⟨Unit,inferInstance,fun _=>z,fun _ _=>1⟩
noncomputable def add (P T:Poly R I):Poly R I:=⟨P.Terms⊕T.Terms,inferInstance,Sum.elim P.scalar T.scalar,Sum.elim P.atom T.atom⟩
noncomputable def mul (P T:Poly R I):Poly R I:=⟨P.Terms×T.Terms,inferInstance,fun t=>P.scalar t.1*T.scalar t.2,fun t i=>P.atom t.1 i*T.atom t.2 i⟩

omit [IsDomain R] [DecidableEq I] in
theorem eval_scalar (z:R) (x:I→R):eval (scalar z) x=z:=by simp [eval,scalar]
omit [IsDomain R] [DecidableEq I] in
theorem eval_add (P T:Poly R I) (x:I→R):eval (add P T) x=eval P x+eval T x:=by
  simp [eval,add,Fintype.sum_sum_type]
omit [IsDomain R] [DecidableEq I] in
theorem eval_mul (P T:Poly R I) (x:I→R):eval (mul P T) x=eval P x*eval T x:=by
  simp only [eval,mul,Fintype.sum_prod_type,Polynomial.eval_mul,Finset.prod_mul_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro t _;apply sum_congr rfl;intro u _;ring

variable {S:I→Type} [∀i,Fintype (S i)] [∀i,Nonempty (S i)] (allDiv:∀x y:R,x∣y∨y∣x) (z:∀i,S i→R)
noncomputable def weight (P:Poly R I) {n:ℕ} (k:Index I n):R:=
  ∑t,P.scalar t*∏i,coefficient allDiv (z i) (P.atom t i) (k i).val

theorem original (P:Poly R I) {n:ℕ} (low:∀t i,(P.atom t i).natDegree<n) (s:(i:I)→S i):
    eval P (fun i=>z i (s i))=∑k:Index I n,term allDiv z (weight allDiv z P) k s:=by
  classical
  let h (i:I) (j:Fin n):=(factor allDiv (z i) j.val).eval (z i (s i))
  let c (t:P.Terms) (i:I) (j:Fin n):=coefficient allDiv (z i) (P.atom t i) j.val
  have local_ (t:P.Terms) (i:I):(P.atom t i).eval (z i (s i))=∑j:Fin n,c t i j*h i j:=by
    have eq_:=congrArg (Polynomial.eval (z i (s i))) (SparseOrdering.exact allDiv (z i) (P.atom t i) (low t i))
    rw [Fin.sum_univ_eq_sum_range (fun j=>coefficient allDiv (z i) (P.atom t i) j*(factor allDiv (z i) j).eval (z i (s i))) n]
    simpa only [Polynomial.eval_finset_sum,Polynomial.eval_mul,eval_C,mul_comm] using eq_.symm
  unfold eval
  simp_rw [local_,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro k _
  simp only [term,weight,Finset.sum_mul,Finset.prod_mul_distrib,c,h]
  apply sum_congr rfl;intro t _;ring

variable {D:Type} [Fintype D] [Nonempty D] {π:R} (sys:Digits π D)
noncomputable def shorten (p:ℕ) (P:Poly R I):Poly R I:=
  ⟨P.Terms,P.finite,P.scalar,fun t i=>SparseDegree.truncate sys p (P.atom t i)⟩

omit [Fintype I] [DecidableEq I] in
theorem short {p:ℕ} (hp:0<p) (P:Poly R I) (t:(shorten sys p P).Terms) (i:I):
    ((shorten sys p P).atom t i).natDegree<Fintype.card D*p:=SparseDegree.low sys p hp _

omit [IsDomain R] [Fintype I] [DecidableEq I] in
theorem product_difference {M:R} {T:Type} (F:Finset T) (g h:T→R) (agrees:∀t∈F,M∣g t-h t):
    M∣(∏t∈F,g t)-∏t∈F,h t:=by
  classical
  induction F using Finset.induction_on with
  | empty=>simp
  | insert t F ht ih=>
    rw [prod_insert ht,prod_insert ht]
    have v:=dvd_add ((agrees t (mem_insert_self ..)).mul_right (∏i∈F,g i))
      ((ih (fun i hi=>agrees i (mem_insert_of_mem hi))).mul_right (h t))
    convert v using 1;ring

omit [IsDomain R] [DecidableEq I] [Nonempty D] in
theorem same (p:ℕ) (P:Poly R I) (x:I→R):π^p∣eval P x-eval (shorten sys p P) x:=by
  change π^p∣(∑t,P.scalar t*∏i,(P.atom t i).eval (x i))-∑t,P.scalar t*∏i,(SparseDegree.truncate sys p (P.atom t i)).eval (x i)
  rw [←Finset.sum_sub_distrib];apply dvd_sum;intro t _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (product_difference univ _ _ (fun i _=>SparseDegree.congruent sys p _ _)) _

#print axioms original
#print axioms short
#print axioms same
end Paper7.SparseProductPoly
