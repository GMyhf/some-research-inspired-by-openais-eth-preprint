import Paper7.CircuitOracleCompactRewrite

namespace Paper7.CircuitLanguages.Relativized.Gates.CompactFile
open SharedCircuit

theorem routed_table (B b : ℕ) (D : List (Fin w)) (p : Program (Op w) n) (u:∀i∈Coordinates.allNames p,i∈D) (cap:w+n≤2^B):
    ((groups B p).flatten).flatMap (rewrite b D)=File.records b (Coordinates.table D p u):=by
  induction p with
  | empty=>rfl
  | @push n p g ih=>
    have fit:w+n≤2^B:=by omega
    rw [groups,List.flatten_cons,List.flatMap_append,Coordinates.table,File.records,
      routed_gate B b D g (fun i h=>u i (List.mem_append_right _ h)) fit,ih _ fit]

theorem complete (c : Circuit w):let B:=CircuitEncoding.Code.width w c.gates;let D:=CompactWords.names c
    let b:=CircuitEncoding.Code.width D.length c.gates
    Counter.MarkScan.header b D.length c.gates++(((groups B c.table).flatten++[ptr B c.output]).flatMap (rewrite b D))=
      File.write (CompactWords.dense c):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let D:=CompactWords.names c
  let b:=CircuitEncoding.Code.width D.length c.gates
  have fit:w+c.gates≤2^B:=by have lim:=CircuitEncoding.Code.room w c.gates;dsimp [B];omega
  have table_ (i : Fin w) (mem:i∈Coordinates.allNames c.table):i∈D:=(CompactWords.same_names c i).mpr
    (List.mem_dedup.mpr (List.mem_append_left _ mem))
  have output (i : Fin w) (eq:c.output=.inl i):i∈D:=(CompactWords.same_names c i).mpr
    (List.mem_dedup.mpr (List.mem_append_right _ (by rw [eq];simp [CircuitEncoding.outputNames])))
  change Counter.MarkScan.header b D.length c.gates++(((groups B c.table).flatten++[ptr B c.output]).flatMap (rewrite b D))=File.write (CompactWords.dense c)
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [routed_table B b D c.table table_ fit,pointer B b D c.output output fit]
  simp only [Counter.MarkScan.header,File.write,CompactWords.dense,List.append_assoc]
  rfl

end Paper7.CircuitLanguages.Relativized.Gates.CompactFile
#print axioms Paper7.CircuitLanguages.Relativized.Gates.CompactFile.complete


