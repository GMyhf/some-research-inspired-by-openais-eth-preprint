import Paper7.NativeConvPairProgram

namespace Paper7.NativeConvPairTable
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w data dst:Term h):Family (h+1):=
  NativeConvPairLoop.program w.up data.up
    (dst.up.plus (((.constant 2:Term (h+1)).times w.up).times (.var (Fin.last h))))
    ((.var (Fin.last h):Term (h+1)).plus (.constant 1))
def program (w data dst N:Term h):Family h:=.each N (body w data dst)
def steps (w data dst:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w data dst).rows (extend v i))

theorem computed (w data dst N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (q:ℕ→ℕ) (bound:ℕ)
    (qb:∀i<N.eval v,q i≤bound) (width:(bound+2)^N.eval v<2^w.eval v)
    (df:data.eval v+w.eval v*N.eval v≤dst.eval v)
    (bits:∀i<N.eval v,view m (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) [])
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps w data dst v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀i<j,
        view out (dst.eval v+2*w.eval v*i) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (i+1)).map q)).1 [] ∧
        view out (dst.eval v+2*w.eval v*i+w.eval v) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (i+1)).map q)).2 []:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,by intro i hi;omega⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w data dst v j)
    have fields:∀i<j+1,view now (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) []:=by
      intro i hi
      have idx:i<N.eval v:=by omega
      have fit:data.eval v+w.eval v*i+w.eval v≤dst.eval v:=by
        have h:=Nat.mul_le_mul_left (w.eval v) idx
        rw [Nat.mul_succ] at h
        omega
      exact (below_view m now (dst.eval v) _ _ old.1 fit).trans (bits i idx)
    have run_:=NativeConvPairLoop.executed w.up data.up
      (dst.up.plus (((.constant 2:Term (h+1)).times w.up).times (.var (Fin.last h))))
      ((.var (Fin.last h):Term (h+1)).plus (.constant 1)) (extend v j) now q bound
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have wid:(bound+2)^(j+1)<2^w.eval v:=lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) width
    have loc:data.eval v+w.eval v*(j+1)≤dst.eval v+2*w.eval v*j:=by
      have h:=Nat.mul_le_mul_left (w.eval v) within
      omega
    have hit:=run_ (fun i hi=>qb i (by omega)) wid loc fields
    have nextRows:steps w data dst v (j+1)=steps w data dst v j++(body w data dst).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [nextRows,rows_append]
    refine ⟨fun i hi=>(hit.1 i (by omega)).trans (old.1 i hi),?_⟩
    intro i hi
    by_cases eq_:i=j
    · subst i;exact hit.2
    · have less:i<j:=by omega
      have fit:dst.eval v+2*w.eval v*i+w.eval v+w.eval v≤dst.eval v+2*w.eval v*j:=by
        have h:=Nat.mul_le_mul_left (2*w.eval v) less
        rw [Nat.mul_succ] at h
        omega
      exact ⟨(below_view now _ _ _ _ hit.1 (by omega)).trans (old.2 i less).1,
        (below_view now _ _ _ _ hit.1 fit).trans (old.2 i less).2⟩

theorem executed (w data dst N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (q:ℕ→ℕ) (bound:ℕ)
    (qb:∀i<N.eval v,q i≤bound) (width:(bound+2)^N.eval v<2^w.eval v)
    (df:data.eval v+w.eval v*N.eval v≤dst.eval v)
    (bits:∀i<N.eval v,view m (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) []):
    let out:=rows 0 m ((program w data dst N).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀i<N.eval v,
        view out (dst.eval v+2*w.eval v*i) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (i+1)).map q)).1 [] ∧
        view out (dst.eval v+2*w.eval v*i+w.eval v) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (i+1)).map q)).2 []:=
  computed w data dst N v m q bound qb width df bits (N.eval v) le_rfl

end Paper7.NativeConvPairTable
#print axioms Paper7.NativeConvPairTable.executed
