import Paper7.NativeRationalCandidateRound
import Paper7.NativeRationalPairPipeline
import Paper7.NativeRationalPairCanonical

namespace Paper7.NativeRationalCandidateTable
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def addr (w base i:Term h):Term h:=base.plus (((.constant 2:Term h).times w).times i)
def body (w r modulus data dst:Term h):Family (h+1):=
  NativeRationalCandidateRound.program w.up r.up modulus.up
    (addr w.up data.up (.var (Fin.last h))) ((addr w.up data.up (.var (Fin.last h))).plus w.up)
    (addr w.up dst.up (.var (Fin.last h)))
def program (w r modulus data dst N:Term h):Family h:=.each N (body w r modulus data dst)
def steps (w r modulus data dst:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w r modulus data dst).rows (extend v i))

theorem computed (w r modulus data dst N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (R M:ℕ)
    (rf:r.eval v+w.eval v≤dst.eval v) (mf:modulus.eval v+w.eval v≤dst.eval v)
    (df:data.eval v+2*w.eval v*N.eval v≤dst.eval v)
    (rb:view m (r.eval v) (w.eval v)=BitStream.low (w.eval v) R [])
    (mb:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) M [])
    (pairs:∀i<N.eval v,
      view m (data.eval v+2*w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convPair R M i).1 [] ∧
      view m (data.eval v+2*w.eval v*i+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convPair R M i).2 [])
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps w r modulus data dst v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀i<j,
        view out (dst.eval v+2*w.eval v*i) (w.eval v)=
          encode (w.eval v) ((NativeRational.candidate R M i).1:Word (w.eval v)) ∧
        view out (dst.eval v+2*w.eval v*i+w.eval v) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.candidate R M i).2 []:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,by intro i hi;omega⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w r modulus data dst v j)
    have idx:j<N.eval v:=by omega
    have fit:data.eval v+2*w.eval v*j+w.eval v+w.eval v≤dst.eval v:=by
      have h:=Nat.mul_le_mul_left (2*w.eval v) idx
      rw [Nat.mul_succ] at h
      omega
    have rnow:=(below_view m now (dst.eval v) _ _ old.1 rf).trans rb
    have mnow:=(below_view m now (dst.eval v) _ _ old.1 mf).trans mb
    have unow:=(below_view m now (dst.eval v) _ _ old.1 (show data.eval v+2*w.eval v*j+w.eval v≤dst.eval v by omega)).trans (pairs j idx).1
    have bnow:=(below_view m now (dst.eval v) _ _ old.1 fit).trans (pairs j idx).2
    have run_:=NativeRationalCandidateRound.computed w.up r.up modulus.up
      (addr w.up data.up (.var (Fin.last h))) ((addr w.up data.up (.var (Fin.last h))).plus w.up)
      (addr w.up dst.up (.var (Fin.last h))) (extend v j) now R M
      (NativeRational.convPair R M j).1 (NativeRational.convPair R M j).2
    repeat rw [Term.lifted] at run_
    simp only [addr,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ (by omega) (by omega) (by omega) (by omega) rnow mnow unow bnow
    have nextRows:steps w r modulus data dst v (j+1)=steps w r modulus data dst v j++(body w r modulus data dst).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [nextRows,rows_append]
    refine ⟨fun i hi=>(hit.1 i (by omega)).trans (old.1 i hi),?_⟩
    intro i hi
    by_cases eq_:i=j
    · subst i;exact hit.2
    · have less:i<j:=by omega
      have kept:dst.eval v+2*w.eval v*i+w.eval v+w.eval v≤dst.eval v+2*w.eval v*j:=by
        have h:=Nat.mul_le_mul_left (2*w.eval v) less
        rw [Nat.mul_succ] at h
        omega
      exact ⟨(below_view now _ _ _ _ hit.1 (by omega)).trans (old.2 i less).1,
        (below_view now _ _ _ _ hit.1 kept).trans (old.2 i less).2⟩

end Paper7.NativeRationalCandidateTable
#print axioms Paper7.NativeRationalCandidateTable.computed
