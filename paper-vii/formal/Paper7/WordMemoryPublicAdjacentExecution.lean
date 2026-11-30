import Paper7.WordMemoryPublicAdjacentTemplate
import Paper7.WordMemoryPublicOutputRanges

/-! Execute a generated adjacent test in the sorted bank. Source wires
are protected below the scratch boundary, and the exact local gate vector
is appended by the real output instructions. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
open Arithmetic Bitonic GateClauses MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public

theorem one_check (b B : ℕ) (k base j tmp : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (x : ℕ → Code b B (k.eval v)) (real:j.eval v<slots (k.eval v))
    (room:base.eval v+slots (k.eval v)*PackedLog.width b B (k.eval v) ≤ tmp.eval v)
    (stored:Events.Stored (PackedLog.width b B (k.eval v)) (base.eval v) (slots (k.eval v)) m x):
    let K:=k.eval v
    let M:=result ((checkSource b B k base j tmp).chunks v) m
    M.2=localAux (wordPins b B K K) (stimulus K (PackedLog.width b B K) x) (j.eval v) ∧
      ∀z:ℕ,z<tmp.eval v → M.1 z=m z:=by
  let K:=k.eval v;let h:=j.eval v
  let W:=PackedLog.width b B K
  let q:=inputs b B k base j
  let C:=if h=0 then first b B else later b B
  have encoding:(checkSource b B k base j tmp).chunks v=(kernelSource C q tmp).chunks v:=by
    by_cases eq:h=0
    · have test:j.eval v ≤ (Term.constant 0:Term p).eval v:=eq.le
      rw [show C=first b B from if_pos eq]
      exact if_pos test
    · have test:¬j.eval v ≤ (Term.constant 0:Term p).eval v:=by change ¬h ≤ 0;omega
      rw [show C=later b B from if_neg eq]
      exact if_neg test
  have live_:h<slots K:=real
  have picked (z : Pair b B):item h z<slots K:=by
    cases z with | mk side i=>cases side <;>simp only [item,Bool.false_eq_true,if_false,if_true] <;>omega
  have fit (z:Pair b B):(q z).addr.eval v<tmp.eval v:=by
    change ((q z).at_ v).cell<_
    rw [physical_pin]
    exact Events.slot_inside W (base.eval v) _ _ (item h z) room (picked z) (bridge b B K z.2)
  have input:(fun z=>sample m ((q z).at_ v))=evaluated b B K h x:=by
    funext z;rw [physical_pin]
    simp only [sample,Bool.xor_false]
    exact stored _ (picked z) (bridge b B K z.2)
  rw [encoding]
  obtain ⟨out,old⟩:=kernel_runs C q tmp v m fit
  exact ⟨out.trans ((congrArg (GateClauses.values C) input).trans (local_source b B K K h x real).symm),old⟩

def checkPrefix (b B : ℕ) (k base tmp : Term p) (v : Fin p → ℕ) (n : ℕ):=
  (List.range n).flatMap (fun j=>(checkSource b B k.up base.up index tmp.up).chunks (extend v j))

theorem checks_prefix (b B : ℕ) (k base tmp : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (x : ℕ → Code b B (k.eval v)) (room:base.eval v+slots (k.eval v)*PackedLog.width b B (k.eval v) ≤ tmp.eval v)
    (stored:Events.Stored (PackedLog.width b B (k.eval v)) (base.eval v) (slots (k.eval v)) m x)
    (n : ℕ) (bounded:n ≤ slots (k.eval v)):
    let K:=k.eval v
    let M:=result (checkPrefix b B k base tmp v n) m
    M.2=(List.range n).flatMap (localAux (wordPins b B K K) (stimulus K (PackedLog.width b B K) x)) ∧
      ∀z:ℕ,z<tmp.eval v → M.1 z=m z:=by
  let K:=k.eval v
  let W:=PackedLog.width b B K
  induction n with
  | zero=>exact ⟨rfl,fun _ _=>rfl⟩
  | succ n ih=>
    let P:=result (checkPrefix b B k base tmp v n) m
    obtain ⟨print_,kept⟩:=ih (by omega)
    have next_:Events.Stored W (base.eval v) (slots K) P.1 x:=by
      intro i hi j
      exact (kept _ (Events.slot_inside W _ _ _ _ room hi j)).trans (stored i hi j)
    have local_ (v' : Fin (p+1) → ℕ) (rd:k.up.eval v'=K) (bd:base.up.eval v'=base.eval v)
        (td:tmp.up.eval v'=tmp.eval v) (jd:(index (k:=p)).eval v'=n):
        let R:=result ((checkSource b B k.up base.up index tmp.up).chunks v') P.1
        R.2=localAux (wordPins b B K K) (stimulus K W x) n ∧ ∀z:ℕ,z<tmp.eval v → R.1 z=P.1 z:=by
      have h:=one_check b B k.up base.up index tmp.up v' P.1
      rw [rd,bd,td,jd] at h
      exact h x bounded room next_
    have step:=local_ (extend v n) (Term.lifted ..) (Term.lifted ..) (Term.lifted ..) (index_value ..)
    have shape:checkPrefix b B k base tmp v (n+1)=checkPrefix b B k base tmp v n++
        (checkSource b B k.up base.up index tmp.up).chunks (extend v n):=by
      rw [checkPrefix,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl
    rw [shape,joined]
    have suffix (g:ℕ → List Bool):(List.range (n+1)).flatMap g=(List.range n).flatMap g++g n:=by
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine ⟨(congrArg₂ List.append print_ step.1).trans (suffix _).symm,fun z h=>(step.2 z h).trans (kept z h)⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.checks_prefix
