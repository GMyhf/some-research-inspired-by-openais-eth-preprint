import Paper7.NativeBinaryAddTemplate

/-! A real Boolean conjunction accumulator composes actual checking
programs while retaining the original source throughout every step. -/
namespace Paper7.NativeBooleanFold
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def step (F:Family k) (flag acc:Term k):Family k:=
  .seq F (gateTemplate acc flag acc (· && ·))

theorem step_value (F:Family k) (flag acc:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Bool)
    (saved:∀j:ℕ,j≤acc.eval v → rows 0 m (F.rows v) j=m j)
    (checked:rows 0 m (F.rows v) (flag.eval v)=p):
    let out:=rows 0 m ((step F flag acc).rows v)
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧ out (acc.eval v)=(m (acc.eval v) && p):=by
  let mid:=rows 0 m (F.rows v)
  dsimp only
  simp only [step,Family.rows,rows_append,gateTemplate,rows]
  constructor
  · intro j hj
    change writeRow 0 mid (gate (acc.eval v) (flag.eval v) (acc.eval v) (· && ·)) j=_
    rw [gate_value,if_neg (by omega)]
    exact saved j (by omega)
  · change writeRow 0 mid (gate (acc.eval v) (flag.eval v) (acc.eval v) (· && ·)) (acc.eval v)=_
    rw [gate_value,if_pos rfl]
    exact congrArg₂ Bool.and (saved _ le_rfl) checked

def runRows (body:ℕ→List Row) (N:ℕ):List Row:=(List.range N).flatMap body

theorem all_from (source m:ℤ→Bool) (acc N:ℕ) (body:ℕ→List Row) (term:ℕ→Bool)
    (same:∀j:ℕ,j<acc → m j=source j)
    (step_:∀i,i<N → ∀mem:ℤ→Bool,(∀j:ℕ,j<acc → mem j=source j) →
      (∀j:ℕ,j<acc → rows 0 mem (body i) j=mem j) ∧
        rows 0 mem (body i) acc=(mem acc && term i)):
    (∀j:ℕ,j<acc → rows 0 m (runRows body N) j=m j) ∧
      rows 0 m (runRows body N) acc=(m acc && (List.range N).all term):=by
  have computed (K:ℕ) (le_:K≤N):
      (∀j:ℕ,j<acc → rows 0 m (runRows body K) j=m j) ∧
        rows 0 m (runRows body K) acc=(m acc && (List.range K).all term):=by
    induction K with
    | zero=>
      change (∀j:ℕ,j<acc → m j=m j) ∧ m acc=(m acc && true)
      exact ⟨fun _ _=>rfl,(Bool.and_true _).symm⟩
    | succ i ih=>
      have first:=ih (by omega)
      let mid:=rows 0 m (runRows body i)
      have next_:=step_ i (by omega) mid (fun j hj=>(first.1 j hj).trans (same j hj))
      have bit:mid acc=(m acc && (List.range i).all term):=first.2
      simp only [runRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
      exact ⟨fun j hj=>(next_.1 j hj).trans (first.1 j hj),next_.2.trans (by rw [bit,Bool.and_assoc])⟩
  exact computed N le_rfl

#print axioms step_value
#print axioms all_from
end Paper7.NativeBooleanFold
