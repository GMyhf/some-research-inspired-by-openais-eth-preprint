import Paper7.NativeRadixBias

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages.Preparation FinitePrecision NativeComplexity.IntegerWeightCode

def total (k N:Term h):Term h:=(k.plus (.constant 1)).times N
def sumAt (k N d:Term h):Term h:=d.plus (total k N)
def biased (k N a d:Term h):Family h:=
  .seq (biasFamily k N d)
    (addTemplate (total k N) a d (sumAt k N d) ((sumAt k N d).plus (total k N)) false)

theorem biased_computed (k N a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (c:ℕ→ℤ)
    (small:∀j<N.eval v,(c j).natAbs<2^k.eval v)
    (fit:a.eval v+(k.eval v+1)*N.eval v≤d.eval v)
    (raw:view m (a.eval v) ((k.eval v+1)*N.eval v)=encode ((k.eval v+1)*N.eval v)
      (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map c):Word ((k.eval v+1)*N.eval v))):
    let out:=rows 0 m ((biased k N a d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      ∀j,j<N.eval v → view out ((sumAt k N d).eval v+(k.eval v+1)*j) (k.eval v+1)=
        BitStream.low (k.eval v+1) (offset (k.eval v) (c j)) []:=by
  let W:=(k.eval v+1)*N.eval v
  let now:=rows 0 m ((biasFamily k N d).rows v)
  have wd:(total k N).eval v=W:=by simp only [total,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
  have sd:(sumAt k N d).eval v=d.eval v+W:=by simp only [sumAt,Term.plus,Term.eval,Bin.eval,wd]
  have bias_:=bias_written k N d v m
  have operand:view now (a.eval v) W=encode W
      (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map c):Word W):=
    (below_view m now (d.eval v) _ W bias_.2 fit).trans raw
  let z:=evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map c)
  have add_:=word_add W (a.eval v) (d.eval v) (d.eval v+W) (d.eval v+W+W) now
    (z:Word W) (bias (k.eval v) (N.eval v):Word W) (by omega) le_rfl le_rfl operand bias_.1
  have old:∀j:ℕ,j<d.eval v → rows 0 now (addRows W (a.eval v) (d.eval v) (d.eval v+W) (d.eval v+W+W) false) j=m j:=by
    intro j hj
    exact (add_old _ _ _ _ _ now false (by omega) le_rfl le_rfl j (by omega)).trans (bias_.2 j hj)
  have encoded:=biased_word (k.eval v) ((List.range (N.eval v)).map c) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact small j (List.mem_range.mp hj))
  rw [List.length_map,List.length_range] at encoded
  simp only [List.map_map,List.flatMap_map] at encoded
  have all_:view (rows 0 now (addRows W (a.eval v) (d.eval v) (d.eval v+W) (d.eval v+W+W) false))
      (d.eval v+W) W=NativeMoment.blocks (N.eval v) (fun j=>BitStream.low (k.eval v+1) (offset (k.eval v) (c j)) []):=
    add_.trans encoded
  simp only [biased,Family.rows,rows_append,add_template,wd,sd,Term.plus,Term.eval,Bin.eval]
  refine ⟨old,?_⟩
  intro j hj
  apply NativeMoment.blocks_field (k.eval v+1) (N.eval v) (d.eval v+W) j
    (fun j=>BitStream.low (k.eval v+1) (offset (k.eval v) (c j)) [])
    (fun _=>by simp only [BitStream.low_length,List.length_nil,Nat.add_zero]) _ hj
  rw [NativeMoment.blocks_length (k.eval v+1) _ _ (fun _=>by simp only [BitStream.low_length,List.length_nil,Nat.add_zero])]
  simpa only [Nat.mul_comm (N.eval v) (k.eval v+1)] using all_

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.biased_computed
