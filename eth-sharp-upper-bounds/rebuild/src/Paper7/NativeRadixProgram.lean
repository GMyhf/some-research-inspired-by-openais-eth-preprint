import Paper7.NativeRadixShift
import Paper7.NativeRadixLoop

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages.Preparation NativeComplexity.IntegerWeightCode

def resultAt (k N d:Term h):Term h:=((sumAt k N d).plus (total k N)).plus (.constant 4)
def decodeProgram (k w N a d:Term h):Family h:=
  .seq (biased k N a d)
    (unbias k w N (sumAt k N d) d (resultAt k N d) ((resultAt k N d).plus (w.times N)))

theorem decoded (k w N a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (c:ℕ→ℤ)
    (small:∀j<N.eval v,(c j).natAbs<2^k.eval v)
    (fit:a.eval v+(k.eval v+1)*N.eval v≤d.eval v)
    (raw:view m (a.eval v) ((k.eval v+1)*N.eval v)=encode ((k.eval v+1)*N.eval v)
      (evalDigits ((2^(k.eval v+1):ℕ):ℤ) ((List.range (N.eval v)).map c):Word ((k.eval v+1)*N.eval v))):
    let out:=rows 0 m ((decodeProgram k w N a d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      ∀j,j<N.eval v → view out ((resultAt k N d).eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
  let W:=(k.eval v+1)*N.eval v
  let mid:=rows 0 m ((biasFamily k N d).rows v)
  let now:=rows 0 m ((biased k N a d).rows v)
  have wd:(total k N).eval v=W:=by simp only [total,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
  have sd:(sumAt k N d).eval v=d.eval v+W:=by simp only [sumAt,Term.plus,Term.eval,Bin.eval,wd]
  have rd:(resultAt k N d).eval v=d.eval v+W+W+4:=by simp only [resultAt,Term.plus,Term.eval,Bin.eval,sd,wd]
  have done_:=biased_computed k N a d v m c small fit raw
  have oldBias:=bias_steps k d v m (N.eval v)
  by_cases empty:N.eval v=0
  · simp only [decodeProgram,Family.rows,unbias,empty,List.range_zero,List.flatMap_nil,rows_append,rows]
    exact ⟨done_.1,by intro j hj;omega⟩
  · have pos:0<N.eval v:=Nat.pos_of_ne_zero empty
    have first:view mid (d.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) []:=by
      simpa only [Nat.mul_zero,Nat.add_zero] using oldBias.2 0 pos
    have width:k.eval v+1≤W:=by
      have h:=Nat.mul_le_mul_left (k.eval v+1) pos
      simpa only [Nat.mul_one] using h
    have half:view now (d.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) []:=by
      have prev:∀j:ℕ,j<d.eval v+W → now j=mid j:=by
        intro j hj
        simp only [now,biased,Family.rows,rows_append,add_template,wd,sd,Term.plus,Term.eval,Bin.eval]
        exact add_old _ _ _ _ _ mid false (by omega) le_rfl le_rfl j hj
      exact (below_view mid now (d.eval v+W) (d.eval v) (k.eval v+1) prev (by omega)).trans first
    have run_:=unbias_steps k w N (sumAt k N d) d (resultAt k N d) ((resultAt k N d).plus (w.times N))
      v now c small (by rw [sd,rd];omega) (by rw [rd];omega)
      (by simp only [Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl) done_.2 half (N.eval v) le_rfl
    simp only [decodeProgram,Family.rows,rows_append]
    exact ⟨fun j hj=>(run_.1 j (by rw [rd];omega)).trans (done_.1 j hj),run_.2⟩

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.decoded
