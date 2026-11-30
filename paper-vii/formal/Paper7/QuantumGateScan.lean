import Paper7.QuantumGateWalk

/-! Execute the original gate records in source order. A single fixed
scan finds the end on the true byte length. The numerical source
registers are regenerated for every record; later gates can read all
earlier outputs in the continuation's actual address window. -/
namespace Paper7.QuantumGateWalk
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes NativeBinary NativeFamilyBounds
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation ResidueSlices
def ideal (F:Family 7) (gs:List (Gate n)) (v:Fin 3→ℕ) (i:ℕ):List Row:=
  if h:i<gs.length then F.rows (regs v i gs[i]) else []
theorem full_scan (F:Family 7) (cap:Term 3) (gs:List (Gate n)) (x z:Basis n)
    (v:=parameters (write gs x z).length n n.size)
    (safe:∀j:Fin gs.length,Inside (cap.eval v) (F.rows (regs v j gs[j.val])))
    (frozen:∀j:Fin gs.length,∀m:ℤ→Bool,agree (write gs x z).length (rows 0 m (F.rows (regs v j gs[j.val]))) m)
    (vs:v=parameters (write gs x z).length n n.size) (room:(write gs x z).length≤cap.eval v):
    let m:=memory (write gs x z)
    agree (cap.eval v) (rows 0 m ((scan F cap).rows v)) (rows 0 m ((List.range gs.length).flatMap (ideal F gs v))):=by
  subst v
  let L:=(write gs x z).length;let m:=memory (write gs x z);let v:=parameters L n n.size;let K:=cap.eval v
  have reached:gs.length≤L:=by
    have h:=Nat.mul_le_mul_left gs.length (show 1≤4+2*n.size by omega)
    rw [Nat.mul_one] at h;dsimp only [L];rw [length_];omega
  let actual:=fun j=> (pass F cap).rows (extend v j)
  let sem:=ideal F gs v
  have run_ (k:ℕ):
      let real_:=rows 0 m ((List.range k).flatMap actual);let ref_:=rows 0 m ((List.range k).flatMap sem)
      agree K real_ ref_ ∧ agree L ref_ m:=by
    induction k with
    | zero=>exact ⟨fun _ _=>rfl,fun _ _=>rfl⟩
    | succ k ih=>
      let real_:=rows 0 m ((List.range k).flatMap actual);let ref_:=rows 0 m ((List.range k).flatMap sem)
      have sf:Inside K (sem k):=by
        unfold sem ideal;split
        · next lt=>exact safe ⟨k,lt⟩
        · intro r hr;contradiction
      have protect:agree L (rows 0 ref_ (sem k)) ref_:=by
        unfold sem ideal;split
        · next lt=>exact frozen ⟨k,lt⟩ ref_
        · intro j _;rfl
      have raw:agree L real_ m:=by
        intro j hj
        by_cases in_:j<K
        · exact (ih.1 j in_).trans (ih.2 j hj)
        · exact False.elim (in_ (hj.trans_le room))
      have chosen:=included F cap gs x z k real_ raw
      have same:=NativeFamilyMemory.congr_below K (sem k) real_ ref_ sf ih.1
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      exact ⟨fun j hj=>(chosen j hj).trans (same j hj),fun j hj=>(protect j hj).trans (ih.2 j hj)⟩
  have trim (k:ℕ) (large:gs.length≤k):(List.range k).flatMap sem=(List.range gs.length).flatMap sem:=by
    induction k with
    | zero=>
      have z:gs.length=0:=by omega
      rw [z]
    | succ k ih=>
      by_cases eq:k+1=gs.length
      · rw [eq]
      · rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih (by omega)]
        simp only [sem,ideal,dif_neg (show ¬k<gs.length by omega),List.append_nil]
  have done:=(run_ L).1;rw [trim L reached] at done;exact done
#print axioms full_scan
end Paper7.QuantumGateWalk
