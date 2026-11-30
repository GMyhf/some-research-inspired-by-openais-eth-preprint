import Paper7.CircuitOracleGateTree

/-! The programmer's explicit argument list bounds every internal
query in a circuit's real file, including recursive oracle gates. -/

namespace Paper7.CircuitLanguages.Relativized.Gates.File
open SharedCircuit Hidden

theorem gate_positive (B : ℕ) (g : Op w n) : 1≤(gate B g).length := by
  cases g <;> exact Nat.succ_le_succ (Nat.zero_le _)

theorem count_records (B : ℕ) (p : Program (Op w) n) : n≤(records B p).length := by
  induction p with
  | empty => rfl
  | push p g ih =>
    rw [records,List.length_append]
    have h := gate_positive B g
    omega

theorem records_fit (c : Circuit w) : (records (CircuitEncoding.Code.width w c.gates) c.table).length≤(write c).length := by
  simp only [write,List.length_append]
  omega

theorem count_fit (c : Circuit w) : c.gates≤(write c).length := (count_records _ c.table).trans (records_fit c)

theorem table_lengths (p : Program (Op w) n) (x : Fin w→Bool) (B cap : ℕ)
    (small : (records B p).length≤cap) : TreeSub.All (fun q : Word => q.length≤cap) (evalTable x p) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    rw [records,List.length_append] at small
    rw [evalTable]
    apply TreeSub.bind_all _ _ _ (ih (by omega))
    intro prev
    cases g with
    | ordinary => trivial
    | ask ps =>
      constructor
      · simp only [List.length_map]
        simp only [gate,List.length_cons,List.length_append,Fields.unary,List.length_replicate,
          List.length_nil] at small
        omega
      · exact fun _ => trivial

theorem total_lengths (c : Circuit w) (is : List (Fin (2^w))) (cap : ℕ) (size : (write c).length≤cap) :
    TreeSub.All (fun q : Word => q.length≤cap) (total c is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [total]
    have ok := table_lengths c.table ((ExposedDigit.bitWord w).symm i) _ cap ((records_fit c).trans size)
    have eval := TreeSub.bind_all _ _ (fun prev => .done (Sum.elim ((ExposedDigit.bitWord w).symm i) prev c.output)) ok (fun _ => trivial)
    exact TreeSub.bind_all _ _ _ eval (fun b => TreeSub.bind_all _ _ _ ih (fun _ => trivial))

end Paper7.CircuitLanguages.Relativized.Gates.File
#print axioms Paper7.CircuitLanguages.Relativized.Gates.File.total_lengths
