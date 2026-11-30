import Paper7.NativeRadixCell

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages.Preparation

def unbiasBody (k w a half dst work:Term h):Family (h+1):=
  cell k.up w.up (a.up.plus ((k.up.plus (.constant 1)).times (ResidueSlices.index h))) half.up
    (dst.up.plus (w.up.times (ResidueSlices.index h))) work.up
def unbias (k w N a half dst work:Term h):Family h:=.each N (unbiasBody k w a half dst work)
def unbiasSteps (k w a half dst work:Term h) (v:Fin h→ℕ) (N:ℕ):List Row:=
  (List.range N).flatMap (fun j=>(unbiasBody k w a half dst work).rows (extend v j))

theorem unbias_steps (k w N a half dst work:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (c:ℕ→ℤ)
    (bounds:∀j<N.eval v,(c j).natAbs<2^k.eval v)
    (af:a.eval v+(k.eval v+1)*N.eval v≤dst.eval v)
    (hf:half.eval v+(k.eval v+1)≤dst.eval v)
    (space:dst.eval v+w.eval v*N.eval v≤work.eval v)
    (ab:∀j<N.eval v,view m (a.eval v+(k.eval v+1)*j) (k.eval v+1)=BitStream.low (k.eval v+1) (offset (k.eval v) (c j)) [])
    (hb:view m (half.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) [])
    (i:ℕ) (within:i≤N.eval v):
    let out:=rows 0 m (unbiasSteps k w a half dst work v i)
    (∀j:ℕ,j<dst.eval v → out j=m j) ∧
      ∀j,j < i → view out (dst.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
  induction i with
  | zero=>exact ⟨fun _ _=>rfl,by intro j hj;omega⟩
  | succ i ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (unbiasSteps k w a half dst work v i)
    have lo:i<N.eval v:=by omega
    have aw:a.eval v+(k.eval v+1)*i+(k.eval v+1)≤dst.eval v:=by
      have h:=Nat.mul_le_mul_left (k.eval v+1) lo
      rw [Nat.mul_succ] at h
      omega
    have dw:dst.eval v+w.eval v*i+w.eval v≤work.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) lo
      rw [Nat.mul_succ] at h
      omega
    have anow:view now (a.eval v+(k.eval v+1)*i) (k.eval v+1)=
        BitStream.low (k.eval v+1) (offset (k.eval v) (c i)) []:=
      (below_view m now (dst.eval v) _ _ old.1 aw).trans (ab i lo)
    have hnow:view now (half.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) []:=
      (below_view m now (dst.eval v) _ _ old.1 hf).trans hb
    have run_:=cell_written k.up w.up
      (a.up.plus ((k.up.plus (.constant 1)).times (ResidueSlices.index h))) half.up
      (dst.up.plus (w.up.times (ResidueSlices.index h))) work.up (extend v i) now (c i)
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last] at run_
    have one:=run_ (bounds i lo) (by omega) (by omega) dw anow hnow
    simp only [unbiasSteps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(one.2 j (by omega)).trans (old.1 j hj),?_⟩
    intro j hj
    by_cases same:j=i
    · subst j
      apply one.1.trans
      rw [Term.lifted]
    · have low:j < i:=by omega
      have fit:dst.eval v+w.eval v*j+w.eval v≤dst.eval v+w.eval v*i:=by
        have h:=Nat.mul_le_mul_left (w.eval v) low
        rw [Nat.mul_succ] at h
        omega
      exact (below_view now _ _ _ _ one.2 fit).trans (old.2 j low)

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.unbias_steps
