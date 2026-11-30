import Paper7.CircuitLanguageResidueVerdict
import Paper7.CircuitLanguageResidueSlices

/-! Write a whole array of answers of independently checked bounded
predicates. Every later execution retains all preceding answers and
the immutable source. -/
namespace Paper7.PermissionExposedVerdictArray
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict

def nth (b:Term d):Term (d+1):=b.up.plus (ResidueSlices.index d)
def flip (b:Term d) (A:Family d):Family d:=.seq A (gateTemplate b b b (fun a _=>!a))
theorem negated (N:ℕ) (b:Term d) (A:Family d) (v:Fin d→ℕ) (raw:ℤ→Bool) (x:Bool)
    (h:Works N A b v raw x):Works N (flip b A) b v raw (!x):=by
  intro m hm
  let M:=rows 0 m (A.rows v)
  obtain ⟨on_,old⟩:=h m hm
  obtain ⟨read_,keep⟩:=singleton b b b (fun a _=>!a) v M
  simp only [flip,Family.rows,rows_append]
  exact ⟨read_.trans (congrArg (!·) on_),fun j lo=>(keep j lo).trans (old j lo)⟩

theorem nth_value (b:Term d) (v:Fin d→ℕ) (j:ℕ):(nth b).eval (extend v j)=b.eval v+j:=by
  simp only [nth,Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]

theorem computed (N:ℕ) (n b:Term d) (A:Family (d+1)) (v:Fin d→ℕ) (raw:ℤ→Bool) (bit:ℕ→Bool)
    (cap:N≤b.eval v) (correct:∀i<n.eval v,Works N A (nth b) (extend v i) raw (bit i))
    (m:ℤ→Bool) (hm:agree N m raw):
    let final:=rows 0 m ((Family.each n A).rows v)
    (∀i<n.eval v,final (b.eval v+i:ℕ)=bit i) ∧ agree (b.eval v) final m:=by
  let step:=fun i=>A.rows (extend v i)
  have sweep (t:ℕ) (ht:t≤n.eval v):
      let M:=rows 0 m ((List.range t).flatMap step)
      (∀i<t,M (b.eval v+i:ℕ)=bit i) ∧ agree (b.eval v) M m:=by
    induction t with
    | zero=>exact ⟨fun _ lt=>by omega,fun _ _=>rfl⟩
    | succ t ih=>
      let M:=rows 0 m ((List.range t).flatMap step)
      obtain ⟨old,initial⟩:=ih (by omega)
      have good:agree N M raw:=fun i hi=>(initial i (by omega)).trans (hm i hi)
      obtain ⟨x,save⟩:=correct t (by omega) M good
      rw [nth_value] at x save
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      constructor
      · intro i hi
        by_cases eq:i=t
        · subst i;exact x
        · exact (save _ (by omega)).trans (old i (by omega))
      · intro i hi;exact (save i (by omega)).trans (initial i hi)
  exact sweep (n.eval v) le_rfl

#print axioms computed
end Paper7.PermissionExposedVerdictArray
