import ClauseRankBank

namespace SharpETH.GeneralSender.ClauseBank
open SharpUpper.Canonical (serial)
open Paper7.NativeDfsLeaf.MaskFile (mask)

def BankContext.radixWord {k} (c : BankContext k) (p r : Nat)
    (cap : 2*c.clauses.length≤2^(c.w+1)) : List c.Digit :=
  (List.range p).map fun j=>
    ⟨(r/(2*c.clauses.length)^j)%(2*c.clauses.length),by
      have h := Nat.mod_lt (r/(2*c.clauses.length)^j) (show 0<2*c.clauses.length by
        have := c.inhabitedBank; omega)
      exact ⟨h.trans_le cap,by omega⟩⟩

theorem actual_digit_wire_numeric {k} (c : BankContext k) (p r : Nat)
    (cap : 2*c.clauses.length≤2^(c.w+1)) :
    c.rankWord (c.radixWord p r cap) =
      serial ((List.range p).map (fun j=>mask (c.w+1)
        ((r/(2*c.clauses.length)^j)%(2*c.clauses.length)))) := by
  simp [BankContext.rankWord,BankContext.radixWord,serialInput,rowBank,
    BankContext.code,Function.comp_def]

theorem exact_history_wire_numeric {k} (c : BankContext k) (p : Nat) (r : Nat) (rs : List Nat)
    (cap : 2*c.clauses.length≤2^(c.w+1)) :
    serialInput c.rankWord ((r::rs).map fun a=>c.radixWord p a cap) =
      serial ((r::rs).map (fun a=>serial ((List.range p).map (fun j=>mask (c.w+1)
        ((a/(2*c.clauses.length)^j)%(2*c.clauses.length)))))) := by
  unfold serialInput rowBank
  rw [List.map_map]
  apply congrArg serial
  apply congrArg (List.map · (r::rs))
  funext a
  exact actual_digit_wire_numeric c p a cap

#print axioms actual_digit_wire_numeric
#print axioms exact_history_wire_numeric
end SharpETH.GeneralSender.ClauseBank
