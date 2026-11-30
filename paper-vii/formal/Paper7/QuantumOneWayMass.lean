import Paper7.QuantumOneWayUncapped

/-! Exact finite counts for the failure event on one physical bit
stream, together with lower and upper bounds for every output of the
uncapped reader on that same stream. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler
open scoped BigOperators
theorem avg_add (k:ℕ) (f g:List Bool→ℝ):avg k (fun w=>f w+g w)=avg k f+avg k g:=by
  induction k generalizing f g with
  | zero=>simp only [at_zero]
  | succ k ih=>simp only [next,ih];ring
theorem avg_sub (k:ℕ) (f g:List Bool→ℝ):avg k (fun w=>f w-g w)=avg k f-avg k g:=by
  induction k generalizing f g with
  | zero=>simp only [at_zero]
  | succ k ih=>simp only [next,ih];ring
theorem avg_le (k:ℕ) (f g:List Bool→ℝ) (h:∀w,f w≤g w):avg k f≤avg k g:=by
  induction k generalizing f g with
  | zero=>simpa only [at_zero] using h []
  | succ k ih=>rw [next,next];exact div_le_div_of_nonneg_right (add_le_add (ih _ _ (fun w=>h (false::w))) (ih _ _ (fun w=>h (true::w)))) (by norm_num)
theorem avg_sum (S:Finset I) (f:I→List Bool→ℝ) (k:ℕ):avg k (fun w=>∑y∈S,f y w)=∑y∈S,avg k (f y):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [constant]
  | insert i S hi ih=>simp only [Finset.sum_insert hi,avg_add,ih]
def miss (o:Option A):ℝ:=if o.isNone then 1 else 0
theorem exhausted (F:QuantumSampler.Tree n) (t k:ℕ) (room:n*t≤k):
    avg k (fun w=>miss (stream t F w))=1-success F t:=by
  have each (o:Option (Bits n)):miss o=1-∑y:Bits n,payoff y o:=by
    cases o with
    | none=>simp [miss,payoff]
    | some z=>simp [miss,payoff]
  simp_rw [each,avg_sub,constant,avg_sum,QuantumOneWay.exact F t k room];rfl
theorem tight (F:QuantumSampler.Tree n) (ok:Nonnegative F) (pos:0<value (total F)) (t k:ℕ) (room:n*t≤k) (y:Bits n):
    massAt t F y≤avg k (fun w=>payoff y (run F w)) ∧
      avg k (fun w=>payoff y (run F w))≤massAt t F y+min 1 ((n:ℝ)*(1/2:ℝ)^t):=by
  have both (w:List Bool):payoff y (stream t F w)≤payoff y (run F w) ∧
      payoff y (run F w)≤payoff y (stream t F w)+miss (stream t F w):=by
    cases h:stream t F w with
    | none=>by_cases e:run F w=some y <;>simp [miss,payoff,e]
    | some z=>rw [retained F t w z h];simp [miss]
  rw [←QuantumOneWay.exact F t k room]
  refine ⟨avg_le k _ _ (fun w=>(both w).1),?_⟩
  have upper:=avg_le k _ _ (fun w=>(both w).2)
  rw [avg_add,exhausted F t k room,←QuantumSampler.actual] at upper
  exact upper.trans (add_le_add_left (QuantumSampler.tail F ok pos t) _)
#print axioms tight
end Paper7.QuantumOneWay
end
