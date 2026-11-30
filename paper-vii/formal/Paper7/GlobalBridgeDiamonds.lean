import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The serial diamond graph in topological order. Its Z-valued adjacency
matrix counts all directed walks of each length; each new diamond doubles
the single possible length. -/
noncomputable section
namespace Paper7.GlobalBridge.Diamonds
open Matrix Finset
open scoped Classical BigOperators Matrix

def V:ℕ→Type
  | 0=>Unit
  | n+1=>Fin 3⊕V n
instance finiteV:(n:ℕ)→Fintype (V n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>letI:=finiteV n;inferInstanceAs (Fintype (Fin 3⊕V n))
instance decV:(r:ℕ)→DecidableEq (V r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r+1 => letI:=decV r;inferInstanceAs (DecidableEq (Fin 3⊕V r))
theorem count (r:ℕ):Fintype.card (V r)=3*r+1:=by
  induction r with
  | zero=>rfl
  | succ r ih=>change Fintype.card (Fin 3⊕V r)=_;rw [Fintype.card_sum,Fintype.card_fin,ih];omega
def start:(r:ℕ)→V r
  | 0 => ()
  | _+1 => Sum.inl 0
def finish:(r:ℕ)→V r
  | 0 => ()
  | r+1 => Sum.inr (finish r)
def fork:Matrix (Fin 3) (Fin 3) ℤ:=!![0,1,1;0,0,0;0,0,0]
def next (r:ℕ):Matrix (Fin 3) (V r) ℤ:=fun i j=>if i≠0 ∧ j=start r then 1 else 0
def adj:(r:ℕ)→Matrix (V r) (V r) ℤ
  | 0 => 0
  | r+1 => Matrix.fromBlocks fork (next r) 0 (adj r)
def U (r:ℕ):Matrix (V r) (V r) ℤ:=1+adj r
def leaf:Matrix (Fin 3) (Fin 3) ℤ:=1+fork
theorem U_step (r:ℕ):U (r+1)=Matrix.fromBlocks leaf (next r) 0 (U r):=by
  ext i j;change (1+Matrix.fromBlocks fork (next r) 0 (adj r)) i j=_
  cases i <;>cases j <;>simp [U,leaf,Matrix.one_apply]
theorem det_leaf:leaf.det=1:=by simp [leaf,fork,Matrix.det_fin_three]
theorem detU (r:ℕ):(U r).det=1:=by
  induction r with
  | zero=>change ((1:Matrix Unit Unit ℤ)+0).det=1;simp
  | succ r ih=>rw [U_step,Matrix.det_fromBlocks_zero₂₁,det_leaf,ih,one_mul]
theorem unitU (r:ℕ):IsUnit ((U r).det):=by rw [detU];exact isUnit_one

theorem binaryU (r:ℕ) (i j:V r):U r i j=0 ∨ U r i j=1:=by
  induction r with
  | zero=>cases i;cases j;exact Or.inr (by simp [U,adj])
  | succ r ih=>
    rw [U_step]
    cases i with
    | inl i=>
      cases j with
      | inl j=>change leaf i j=0 ∨ leaf i j=1;fin_cases i <;>fin_cases j <;>decide
      | inr j=>change next r i j=0 ∨ next r i j=1;unfold next;split <;>simp
    | inr i=>cases j with |inl j=>exact Or.inl rfl|inr j=>exact ih i j

theorem sum_step (r:ℕ) (f:V (r+1)→ℤ):(∑i,f i)=(∑i:Fin 3,f (.inl i))+(∑j:V r,f (.inr j)):=Fintype.sum_sum_type f

theorem power_bottom (r n:ℕ) (v:V r) (j:V (r+1)):
    (adj (r+1)^n) (Sum.inr v) j=Sum.elim (fun _=>0) (fun z=>(adj r^n) v z) j:=by
  induction n generalizing v j with
  | zero=>cases j <;>simp [Matrix.one_apply]
  | succ n ih=>
    rw [pow_succ',Matrix.mul_apply,sum_step]
    change (∑x:Fin 3,(0:ℤ)*(adj (r+1)^n) (.inl x) j)+(∑x:V r,adj r v x*(adj (r+1)^n) (.inr x) j)=_
    simp only [zero_mul,sum_const_zero,zero_add,ih]
    cases j with |inl _=>simp|inr z=>simp [pow_succ' (adj r),Matrix.mul_apply]

theorem branch_step (r n:ℕ) (b:Fin 3) (hb:b≠0) (j:V r):
    (adj (r+1)^(n+1)) (.inl b) (.inr j)=(adj r^n) (start r) j:=by
  rw [pow_succ',Matrix.mul_apply,sum_step]
  change (∑i:Fin 3,fork b i*(adj (r+1)^n) (.inl i) (.inr j))+
    (∑i:V r,next r b i*(adj (r+1)^n) (.inr i) (.inr j))=_
  have z (i:Fin 3):fork b i=0:=by fin_cases b <;>fin_cases i <;>first|contradiction|rfl
  simp [z,next,hb,power_bottom]
theorem first_step (r n:ℕ) (j:V r):
    (adj (r+1)^(n+1)) (start (r+1)) (.inr j)=
      (adj (r+1)^n) (.inl 1) (.inr j)+(adj (r+1)^n) (.inl 2) (.inr j):=by
  rw [pow_succ',Matrix.mul_apply,sum_step]
  change (∑i:Fin 3,fork 0 i*(adj (r+1)^n) (.inl i) (.inr j))+
    (∑i:V r,next r 0 i*(adj (r+1)^n) (.inr i) (.inr j))=_
  simp [Fin.sum_univ_three,fork,next]
theorem paths (r n:ℕ):(adj r^n) (start r) (finish r)=if n=2*r then (2:ℤ)^r else 0:=by
  induction r generalizing n with
  | zero=>
    cases n with
    | zero=>simp [start,finish]
    | succ n=>simp [adj,start,finish,zero_pow (Nat.succ_ne_zero n)]
  | succ r ih=>
    cases n with
    | zero=>simp [start,finish]
    | succ n=>
      change (adj (r+1)^(n+1)) (start (r+1)) (.inr (finish r))=_
      rw [first_step];cases n with
      | zero=>simp;omega
      | succ n=>
        rw [branch_step r n 1 (by decide),branch_step r n 2 (by decide),ih]
        by_cases h:n=2*r
        · rw [if_pos h,if_pos (by omega)];ring
        · rw [if_neg h,if_neg (by omega)];simp

end Paper7.GlobalBridge.Diamonds
#print axioms Paper7.GlobalBridge.Diamonds.detU
#print axioms Paper7.GlobalBridge.Diamonds.paths
