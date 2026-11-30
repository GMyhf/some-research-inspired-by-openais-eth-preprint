import Paper7.AlgebraPermissionTransferRankOffset
import Paper7.WordMultiTapeUniformFamily
import Paper7.AlgebraPermissionTransferSolver

/-! The column test uses only additions, multiplications and natural
subtractions of the real loop counters. Six times the column index
avoids a host-side binomial or division in the emitter. -/
namespace Paper7.PermissionTransferRankPolynomial
open PermissionTransferIndices PermissionTransferRankOffset PermissionTransferTables
  WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def p₂ (n:ℕ):=(n+1)*(n+2)
def p₃ (n:ℕ):=p₂ n*(n+3)
def six (h i j k:ℕ):=(p₃ h-p₃ (h-i))+3*(p₂ (h-i)-p₂ (h-i-j))+6*k
def p₂T (n:Term u):=(n.plus (.constant 1)).times (n.plus (.constant 2))
def p₃T (n:Term u):=(p₂T n).times (n.plus (.constant 3))
def sixT (h i j k:Term u):=let m:=h.minus i;let n:=m.minus j
  (((p₃T h).minus (p₃T m)).plus ((Term.constant 3).times ((p₂T m).minus (p₂T n)))).plus ((Term.constant 6).times k)

theorem twos (m:ℕ):2*(m+2).choose 2=p₂ m:=by
  have d:=Nat.descFactorial_eq_factorial_mul_choose (m+2) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at d
  unfold p₂;omega
theorem sixes (m:ℕ):6*(m+3).choose 3=p₃ m:=by
  have d:=Nat.descFactorial_eq_factorial_mul_choose (m+3) 3
  norm_num [Nat.descFactorial_succ,Nat.factorial] at d
  rw [show m+3-2=m+1 by omega] at d
  unfold p₃ p₂;nlinarith

theorem formula (h i j k:ℕ) (ok:i+j+k≤h):six h i j k=6*ordinal h i j k:=by
  have a:=outer h i (by omega);have b:=inner h i j (by omega)
  have p:=sixes h;have q:=sixes (h-i);have s:=twos (h-i);have u:=twos (h-i-j)
  unfold six ordinal;omega

theorem evaluated (h i j k:Term u) (v:Fin u→ℕ):(sixT h i j k).eval v=six (h.eval v) (i.eval v) (j.eval v) (k.eval v):=by
  simp only [sixT,p₃T,p₂T,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,six,p₃,p₂]

theorem size (h:ℕ):6*ncol h=p₃ h:=by rw [PermissionTransferSolver.ncols,sixes]
theorem original {h:ℕ} (i:Fin (ncol h)):let s:=get i
    six h s.val.1 s.val.2.1 s.val.2.2=6*i.val:=by
  dsimp only
  rw [formula _ _ _ _ (get i).property,exact_index]

#print axioms formula
#print axioms size
#print axioms original
end Paper7.PermissionTransferRankPolynomial
