import Paper7.CircuitLanguageResidueVerdict

/-! Short fixed Boolean programs with bounded XOR, AND, OR or any
other two-bit transition. The accumulator and child result are real
adjacent cells of the ordinary machine's memory. -/
namespace Paper7.PermissionModulusFold
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation CircuitLanguages.Preparation.ResidueVerdict
def pair (b:Term k) (op:Bool→Bool→Bool) (A B:Family k):Family k:=.seq A (.seq B (combine b op))
def loop (n b:Term k) (op:Bool→Bool→Bool) (init:Bool) (body:Family (k+1)):Family k:=
  .seq (put b init) (.each n (.seq body (combine b.up op)))
def fold (op:Bool→Bool→Bool) (init:Bool) (f:ℕ→Bool):ℕ→Bool
  | 0=>init
  | j+1=>op (fold op init f j) (f j)

theorem pair_value (N:ℕ) (b:Term k) (op:Bool→Bool→Bool) (A B:Family k) (v:Fin k→ℕ) (raw:ℤ→Bool)
    (fit:N≤b.eval v) (x y:Bool) (first:Works N A b v raw x) (second:Works N B (next b) v raw y):
    Works N (pair b op A B) b v raw (op x y):=by
  intro m data
  let a:=rows 0 m (A.rows v);let c:=rows 0 a (B.rows v)
  obtain ⟨left_,kept⟩:=first m data
  have plus:(next b).eval v=b.eval v+1:=rfl
  obtain ⟨right_,saved⟩:=second a (fun i lo=>(kept i (by omega)).trans (data i lo))
  have acc:c (b.eval v)=x:=(saved _ (by rw [plus];omega)).trans left_
  obtain ⟨val,old⟩:=singleton b (next b) b op v c
  simp only [pair,Family.rows,rows_append]
  exact ⟨val.trans (by rw [acc,show c ((next b).eval v)=y from right_]),fun i hi=>(old i hi).trans
    ((saved i (by rw [plus];omega)).trans (kept i hi))⟩

theorem loop_value (N:ℕ) (n b:Term k) (op:Bool→Bool→Bool) (init:Bool) (body:Family (k+1))
    (v:Fin k→ℕ) (raw:ℤ→Bool) (fit:N≤b.eval v) (vals:ℕ→Bool)
    (every:∀j,j<n.eval v → Works N body (next b.up) (extend v j) raw (vals j)):
    Works N (loop n b op init body) b v raw (fold op init vals (n.eval v)):=by
  intro m data
  let start:=rows 0 m ((put b init).rows v)
  let step_:=fun j=>body.rows (extend v j)++(combine b.up op).rows (extend v j)
  have high (j:ℕ):(next b.up).eval (extend v j)=b.eval v+1:=by change b.up.eval (extend v j)+1=_;rw [Term.lifted]
  have trace (i:ℕ) (bound:i≤n.eval v):
      let o:=rows 0 start ((List.range i).flatMap step_)
      o (b.eval v)=fold op init vals i ∧ ∀j:ℕ,j<b.eval v → o j=m j:=by
    induction i with
    | zero=>exact constant N b v raw init m data
    | succ i ih=>
      let old:=rows 0 start ((List.range i).flatMap step_)
      let now_:=rows 0 old (body.rows (extend v i))
      obtain ⟨sofar,kept⟩:=ih (by omega)
      obtain ⟨val,safe⟩:=every i (by omega) old (fun j hj=>(kept j (by omega)).trans (data j hj))
      have acc:now_ (b.eval v)=fold op init vals i:=(safe _ (by rw [high];omega)).trans sofar
      obtain ⟨result_,prev⟩:=singleton b.up (next b.up) b.up op (extend v i) now_
      simp only [Term.lifted] at result_ prev
      dsimp only;simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,step_,rows_append,fold]
      exact ⟨result_.trans (by rw [acc,show now_ ((next b.up).eval (extend v i))=vals i from val]),
        fun j hj=>(prev j hj).trans ((safe j (by rw [high];omega)).trans (kept j hj))⟩
  simpa only [loop,Family.rows,rows_append] using trace (n.eval v) le_rfl

theorem some_ (f:ℕ→Bool) (n:ℕ):fold (· || ·) false f n=true ↔ ∃i,i<n ∧ f i=true:=by
  induction n with
  | zero=>simp [fold]
  | succ n ih=>
    rw [fold,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h);exact ⟨i,by omega,h⟩;exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩;by_cases atN:i=n
      · exact .inr (atN ▸ h)
      · exact .inl ⟨i,by omega,h⟩
theorem all_ (f:ℕ→Bool) (n:ℕ):fold (· && ·) true f n=true ↔ ∀i,i<n → f i=true:=by
  induction n with
  | zero=>simp [fold]
  | succ n ih=>
    rw [fold,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨earlier,last⟩ i hi;by_cases atN:i=n
      · exact atN ▸ last
      · exact earlier i (by omega)
    · intro h;exact ⟨fun i hi=>h i (by omega),h n (by omega)⟩
#print axioms loop_value
end Paper7.PermissionModulusFold
