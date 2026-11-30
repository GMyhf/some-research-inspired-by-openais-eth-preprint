import Paper7.CircuitLanguageResiduePlacement
import Paper7.NativeBinaryAddTemplate
import Paper7.WordMultiTapeFormulaConnectives
import Paper7.WordMultiTapeFormulaAssignment

/-! Combine checked predicates on one immutable input prefix. Conjunction
and bounded existential search use real Boolean rows and retain their
accumulators while subsequent predicates reuse the same work region. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueVerdict
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def Works (N : ℕ) (F : Family k) (b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (bit : Bool) : Prop:=
  ∀m : ℤ→Bool,agree N m raw→let out:=rows 0 m (F.rows v)
    out (b.eval v)=bit ∧ ∀i : ℕ,i<b.eval v→ out i=m i
def next (b : Term k):=b.plus (.constant 1)
def put (b : Term k) (v : Bool):=gateTemplate b b b (fun _ _=>v)
def combine (b : Term k) (f : Bool→Bool→Bool):=gateTemplate b (next b) b f
def both (b : Term k) (A B : Family k):=Family.seq A (.seq B (combine b (· && ·)))
def any (n b : Term k) (body : Family (k+1)):=
  Family.seq (put b false) (.each n (.seq body (combine b.up (· || ·))))

theorem singleton (a c b : Term k) (f : Bool→Bool→Bool) (v : Fin k→ℕ) (m : ℤ→Bool) :
    let out:=rows 0 m ((gateTemplate a c b f).rows v)
    out (b.eval v)=f (m (a.eval v)) (m (c.eval v)) ∧ ∀i : ℕ,i<b.eval v→ out i=m i:=by
  dsimp only;constructor
  · change writeRow 0 m (gate (a.eval v) (c.eval v) (b.eval v) f) (b.eval v)=_
    rw [gate_value,if_pos rfl]
  · intro i h;change writeRow 0 m (gate (a.eval v) (c.eval v) (b.eval v) f) i=_
    rw [gate_value,if_neg (by omega)]

theorem constant (N : ℕ) (b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (bit : Bool) :
    Works N (put b bit) b v raw bit:=by intro m _;exact singleton b b b (fun _ _=>bit) v m
theorem conjunction (N : ℕ) (b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (fits : N≤b.eval v)
    (A B : Family k) (x y : Bool) (first : Works N A b v raw x) (second : Works N B (next b) v raw y) :
    Works N (both b A B) b v raw (x && y):=by
  intro m data
  let A':=rows 0 m (A.rows v)
  let B':=rows 0 A' (B.rows v)
  have ⟨left_,old⟩:=first m data
  have safe : agree N A' raw:=fun i lo=>(old i (by omega)).trans (data i lo)
  have ⟨right_,before⟩:=second A' safe
  have at_ : (next b).eval v=b.eval v+1:=rfl
  have keep : B' (b.eval v)=x:=(before (b.eval v) (by rw [at_];omega)).trans left_
  obtain ⟨join,same⟩:=singleton b (next b) b (· && ·) v B'
  simp only [both,Family.rows,rows_append]
  exact ⟨join.trans (by rw [keep,show B' ((next b).eval v)=y from right_]),fun i lo=>(same i lo).trans ((before i (by rw [at_];omega)).trans (old i lo))⟩

theorem alternatives (N : ℕ) (n b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (fits : N≤b.eval v)
    (body : Family (k+1)) (yes : ℕ→Bool)
    (each : ∀j<n.eval v,Works N body (next b.up) (extend v j) raw (yes j)) :
    Works N (any n b body) b v raw ((List.range (n.eval v)).any yes):=by
  intro m data
  let start:=rows 0 m ((put b false).rows v)
  let step_:=fun j=>((body.rows (extend v j))++(combine b.up (· || ·)).rows (extend v j))
  have lift (j : ℕ) : (next b.up).eval (extend v j)=b.eval v+1:=by change b.up.eval (extend v j)+1=_;rw [Term.lifted]
  have fold (l : ℕ) (lim : l≤n.eval v) :
      let out:=rows 0 start ((List.range l).flatMap step_)
      out (b.eval v)=(List.range l).any yes ∧ ∀i : ℕ,i<b.eval v→ out i=m i:=by
    induction l with
    | zero=>exact (constant N b v raw false) m data
    | succ l ih=>
      let old:=rows 0 start ((List.range l).flatMap step_)
      let now_:=rows 0 old (body.rows (extend v l))
      obtain ⟨prior,saved⟩:=ih (by omega)
      obtain ⟨bit,unchanged⟩:=each l (by omega) old (fun i lo=>(saved i (by omega)).trans (data i lo))
      have acc : now_ (b.eval v)=(List.range l).any yes:=(unchanged _ (by rw [lift];omega)).trans prior
      obtain ⟨result_,prev⟩:=singleton b.up (next b.up) b.up (· || ·) (extend v l) now_
      simp only [Term.lifted] at result_ prev
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.any_append,List.any_cons,List.any_nil,Bool.or_false,step_,rows_append]
      exact ⟨result_.trans (by rw [acc,show now_ ((next b.up).eval (extend v l))=yes l from bit]),
        fun i lo=>(prev i lo).trans ((unchanged i (by rw [lift];omega)).trans (saved i lo))⟩
  simpa only [any,Family.rows,rows_append] using fold (n.eval v) le_rfl

end Paper7.CircuitLanguages.Preparation.ResidueVerdict
#print axioms Paper7.CircuitLanguages.Preparation.ResidueVerdict.alternatives

