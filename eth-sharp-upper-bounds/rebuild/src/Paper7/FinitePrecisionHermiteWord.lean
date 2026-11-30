import Paper7.FinitePrecisionBitPolynomial
import Paper7.FinitePrecisionHermiteEmitter

/-! The emitted row pair as an actual Boolean network. The numerator
is a low-coefficient vector followed by a signed word Horner scan.
The denominator is the zeroth coefficient of its integer expression. -/

namespace Paper7.HermiteWord

open BinaryPanel WordSimulation HermiteEmitter HermiteEmitter.Expr Polynomial Finset
open scoped BigOperators Polynomial

variable {I:Type} {J B Q:ℕ}

def read (J B j:ℕ) : Code (Port J B) B :=
  if h:j<J then .wire (fun v=>(⟨j,h⟩,v)) else literal B 0

def atIndex (a:Fin J→ℤ) (j:ℕ):ℤ := if h:j<J then a ⟨j,h⟩ else 0

theorem read_run (a:Fin J→ℤ) (j:ℕ) : (read J B j).run (state B a)=enc B (atIndex a j) := by
  by_cases h:j<J
  · rw [read,dif_pos h,atIndex,dif_pos h];rfl
  · rw [read,dif_neg h,atIndex,dif_neg h,literal_run]

theorem read_cost (j:ℕ) : (read J B j).gates≤B := by
  by_cases h:j<J
  · rw [read,dif_pos h,Block.gates];omega
  · rw [read,dif_neg h,literal_cost]

def hornerCode (v:ℤ) (J B:ℕ) : ℕ→ℕ→Code (Port J B) B
  | 0,_=>literal B 0
  | m+1,j=>bind .add (read J B j) (bind .mul (literal B v) (hornerCode v J B m (j+1)))

theorem horner_run (a:Fin J→ℤ) (v:ℤ) (m j:ℕ) :
    (hornerCode v J B m j).run (state B a)=enc B (horner (atIndex a) v m j) := by
  induction m generalizing j with
  | zero=>exact literal_run .. 
  | succ m ih=>exact bind_run .add _ _ _ (read_run a j) (bind_run .mul _ _ _ (literal_run ..) (ih _))

theorem horner_cost (v:ℤ) (m j:ℕ) :
    (hornerCode v J B m j).gates≤B+m*(2*B+2*gateBudget B) := by
  induction m generalizing j with
  | zero=>simp [hornerCode,literal_cost]
  | succ m ih=>
    apply (bind_cost ..).trans
    have a:=read_cost (J:=J) (B:=B) j
    have b:=bind_cost .mul (literal (I:=Port J B) B v) (hornerCode v J B m (j+1))
    rw [literal_cost] at b;rw [Nat.succ_mul]
    have z:=ih (j+1);omega

def originWord (B:ℕ) (P:Expr) : Code I B := (lower 1 B P).project (fun v=>(0,v))

theorem origin_run (P:Expr) (u:I→Bool) : (originWord B P).run u=enc B (P.scalar 0) := by
  funext v
  change (lower 1 B P).run u (0,v)=_
  rw [lower_run,scalar_spec,←coeff_zero_eq_eval_zero];rfl

theorem origin_cost (P:Expr) : (originWord (I:=I) B P).gates≤P.nodes*panelBudget 1 B := by
  rw [originWord,Block.gates_project];exact lower_cost _

variable (x:Fin Q→ℤ) (n:Fin Q→ℕ) (i:Fin Q)

def body (B j:ℕ) : Code I B :=
  .seq (lower (n i) B (localExpr x n i j)) (hornerCode (-(x i)) (n i) B (n i) 0)

theorem body_run (j:ℕ) (u:I→Bool) :
    (body x n i B j).run u=enc B (horner (get ((localExpr x n i j).dense (n i))) (-(x i)) (n i) 0) := by
  change (hornerCode _ _ _ _ _).run ((lower _ _ _).run u)=_
  rw [lower_run,horner_run]
  congr 2;funext t;by_cases ht:t<n i
  · rw [atIndex,dif_pos ht,get_lt _ ht];exact (dense_spec (localExpr x n i j) (n i) ⟨t,ht⟩).symm
  · rw [atIndex,dif_neg ht];unfold Expr.get;rw [dif_neg ht]

/-- Output words correspond to the signed numerator and denominator
respectively. No semantic projection of an unevaluated rational is used. -/
def pair (B j:ℕ) : Block I (Fin B⊕Fin B) :=
  .fork (bind .mul (originWord B (nodalExpr x n i (.value 0))) (body x n i B j))
    (originWord B ((denExpr x n i).power (n i+1)))

theorem pair_run (j:ℕ) (u:I→Bool) :
    (pair x n i B j).run u=Sum.elim (enc B (emit x n i j).1) (enc B (emit x n i j).2) := by
  change Sum.elim _ _=Sum.elim _ _
  congr 1
  · exact bind_run .mul _ _ _ (origin_run ..) (body_run ..)
  · rw [origin_run,scalar_spec,poly_power,eval_pow,←scalar_spec];rfl

#print axioms horner_cost
#print axioms pair_run

end Paper7.HermiteWord
