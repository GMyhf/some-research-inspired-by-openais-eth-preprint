import Paper7.WordClassBanks

namespace Paper7.WordClass

open WordSimulation WordSimulation.Division WordSimulation.Extra

private theorem ring_bound (op : RingOp) (l r : Fin w→I) (h : w≤P) :
    (op.block l r).gates ≤ Native.limit P := by
  apply (op.block_cost l r).trans
  apply le_trans _ ((Native.square_le_limit w).trans (Native.limit_mono h))
  cases op <;> simp only [RingOp.extra] <;> nlinarith

theorem row_gates (P : ℕ) (d : OpRow) (h : 0<n) (o : Opcode) :
    (nativeRow P h d o).compile.gates ≤ Native.limit P := by
  let w := min d.width P
  have hw : w≤P := min_le_right ..
  have square := (Native.square_le_limit w).trans (Native.limit_mono hw)
  have one : 1≤Native.limit P := (by nlinarith : 1≤120*(w+1)^2).trans square
  cases o with
  | copy => exact Nat.zero_le _
  | truth => exact one
  | literal => exact (by nlinarith : 2≤120*(w+1)^2).trans square
  | add | sub | mul => exact ring_bound _ _ _ hw
  | compare =>
    change (compare _ _).gates+0≤_
    exact (compare_cost ..).trans ((by nlinarith : 8*w+1≤120*(w+1)^2).trans square)
  | resize => exact one
  | inverse =>
    change ((inverseCircuit w (Nat.clog 2 w)).reindex _).gates≤_
    rw [Block.gates_reindex]
    apply (inverseCircuit_cost ..).trans
    apply le_trans _ (Native.limit_mono hw)
    unfold Native.limit
    nlinarith [Nat.zero_le (Nat.clog 2 w*(w+1)^2)]
  | divide =>
    change (Division.divide _ _).gates+0≤_
    exact (divide_cost ..).trans (Native.limit_mono hw)

theorem push_gates (s : State P I) (d : OpRow) :
    (push s d).circuit.compile.gates ≤ s.circuit.compile.gates+Native.limit P := by
  exact Nat.add_le_add_left (by simpa [push,Native.compile,Block.gates,wire] using row_gates P d s.nonempty (tag d.opcode)) _

theorem bank_gates (P : ℕ) (ds : List OpRow) (s : State P I) :
    (loadRows P ds s).circuit.compile.gates≤s.circuit.compile.gates+ds.length*Native.limit P := by
  induction ds generalizing s with
  | nil => simp [loadRows]
  | cons d ds ih =>
    calc
      _ ≤ (push s d).circuit.compile.gates+ds.length*Native.limit P := ih (push s d)
      _ ≤ _ := by
        have b := push_gates s d
        rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

theorem controller_gates (P n q : ℕ) (d : Controller) :
    (controller P n q d).compile.gates≤1+d.body.length*Native.limit P := by
  exact bank_gates P d.body (initial P n)

end Paper7.WordClass
#print axioms Paper7.WordClass.controller_gates
