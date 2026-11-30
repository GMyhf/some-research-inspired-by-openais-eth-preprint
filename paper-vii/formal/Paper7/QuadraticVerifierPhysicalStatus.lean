import Paper7.QuadraticVerifierPhysicalActions

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def stateFlag (pick : Bool) (qs : List (Poly n)):Bool:=(selected qs).elim false
  (fun r=>decide ((QuadraticVerifier.pivot (affinePart qs[r.val])).isSome=pick))
def mode : Tape.Decision n→Bool×Bool
  | .done=>(false,false)
  | .stop=>(false,true)
  | .solve ..=>(true,false)

theorem flags (qs : List (Poly n)):(stateFlag true qs,stateFlag false qs)=mode (answer qs):=by
  rw [selected_answer];unfold stateFlag
  cases h:selected qs with
  | none=>rfl
  | some i=>
    cases hp:QuadraticVerifier.pivot (affinePart qs[i.val]) <;>simp [resultRow,hp,mode]

theorem original_flags (qs : List (Poly n)):
    (stateFlag true (sortedRows qs.length qs),stateFlag false (sortedRows qs.length qs))=mode (Tape.tag (inspect (echelon qs).lin (echelon qs).affine)):=by
  rw [flags,stage_action]

def status (pick : Bool) (N S bank : Term k):Formula k:=
  let i:=last k
  let v:=isLinear N.up (rowAt N.up bank.up i)
  Formula.any S (binary Bool.and (selectedRow N.up S.up bank.up i) (same pick v))

theorem status_value (choice : Bool) (N S bank : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (dst : ℕ) (qs : List (Poly n))
    (B:Bank mem dst (bank.eval v) qs) (dim:N.eval v=n) (size:S.eval v=qs.length):
    (status choice N S bank).Yields v mem dst (stateFlag choice qs):=by
  let gate:=fun i : Fin qs.length=>decide (selected qs=some i) && decide ((QuadraticVerifier.pivot (affinePart qs[i.val])).isSome=choice)
  have each (i : Fin qs.length):let V:=CounterCode.Stmt.Emitter.extend v i.val
      (binary Bool.and (selectedRow N.up S.up bank.up (last k)) (same choice (isLinear N.up (rowAt N.up bank.up (last k))))).Yields V mem dst (gate i):=by
    let V:=CounterCode.Stmt.Emitter.extend v i.val
    have ctrl:=selected_value N.up S.up bank.up (last k) V mem dst qs i (by simpa only [V,Term.lifted] using B)
      (by simpa only [V,Term.lifted] using dim) (by simpa only [V,Term.lifted] using size) (last_value ..)
    have hv:=has_value N.up (rowAt N.up bank.up (last k)) V mem dst qs[i.val]
      (by simpa only [V,row_value,Term.lifted,last_value,dim] using B i) (by simpa only [V,Term.lifted] using dim)
    have test:(same choice (isLinear N.up (rowAt N.up bank.up (last k)))).Yields V mem dst
      (decide ((QuadraticVerifier.pivot (affinePart qs[i.val])).isSome=choice)):=by
      refine ⟨?_,?_⟩
      · cases choice with
        | true=>exact hv.1
        | false=>exact ⟨hv.1,trivial⟩
      · rw [same_value,hv.2]
    exact binary_results _ _ _ ctrl test
  have res:=bounded S _ v mem dst _ gate size each
  refine ⟨res.1,res.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr
  unfold stateFlag;cases h:selected qs <;>simp [gate,h]

theorem lift_stored {q : Poly n} {m mem : ℤ→Bool} {base dst start : ℕ} (H:Stored m base start q)
    (agree_:agree base m mem) (later:base≤dst):Stored mem dst start q:=by
  intro j hj;obtain ⟨a,b⟩:=H j hj
  exact ⟨a.trans_le later,(agree_ _ a).symm.trans b⟩
theorem lift_bank {qs : List (Poly n)} {m mem : ℤ→Bool} {base dst start : ℕ} (H:Bank m base start qs)
    (agree_:agree base m mem) (later:base≤dst):Bank mem dst start qs:=fun i=>lift_stored (H i) agree_ later

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.status_value

