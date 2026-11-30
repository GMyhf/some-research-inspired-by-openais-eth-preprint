import Paper7.NativeConvPairTable

namespace Paper7.NativeRationalPairPipeline
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def stateAt (w data N:Term h):Term h:=data.plus (w.times N)
def output (w data N:Term h):Term h:=(stateAt w data N).plus ((.constant 2:Term h).times w)
def prepare (w r modulus data N:Term h):Family h:=
  .seq (copyTemplate w r (stateAt w data N))
    (copyTemplate w modulus ((stateAt w data N).plus w))
def program (w r modulus data N:Term h):Family h:=
  .seq (prepare w r modulus data N)
    (.seq (NativeEuclidLoop.program w (stateAt w data N) data (output w data N) N)
      (NativeConvPairTable.program w data (output w data N) N))

theorem prepared (w r modulus data N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (R M:ℕ)
    (rf:r.eval v+w.eval v≤data.eval v) (mf:modulus.eval v+w.eval v≤data.eval v)
    (rb:view m (r.eval v) (w.eval v)=BitStream.low (w.eval v) R [])
    (mb:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) M []):
    let out:=rows 0 m ((prepare w r modulus data N).rows v)
    (∀i:ℕ,i<data.eval v → out i=m i) ∧
      view out ((stateAt w data N).eval v) (w.eval v)=BitStream.low (w.eval v) R [] ∧
      view out ((stateAt w data N).eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=by
  have sv:(stateAt w data N).eval v=data.eval v+w.eval v*N.eval v:=by
    simp only [stateAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  let one:=rows 0 m (copyRows (w.eval v) (r.eval v) ((stateAt w data N).eval v))
  have first:view one ((stateAt w data N).eval v) (w.eval v)=BitStream.low (w.eval v) R []:=
    (copy_value _ _ _ m (Or.inl (by omega))).trans rb
  have second:view one (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=
    (NativeEuclidRound.copied_else _ _ _ _ _ m (Or.inl (by omega))).trans mb
  simp only [prepare,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  exact ⟨fun i hi=>(copy_other _ _ _ _ one (Or.inl (by omega))).trans
      (copy_other _ _ _ _ m (Or.inl (by omega))),
    (NativeEuclidRound.copied_else _ _ _ _ _ one (Or.inl le_rfl)).trans first,
    (copy_value _ _ _ one (Or.inl (by omega))).trans second⟩

theorem computed (w r modulus data N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (R M bound:ℕ)
    (rbnd:R≤bound) (mbnd:M≤bound) (small:bound<2^w.eval v)
    (width:(bound+2)^N.eval v<2^w.eval v)
    (rf:r.eval v+w.eval v≤data.eval v) (mf:modulus.eval v+w.eval v≤data.eval v)
    (rb:view m (r.eval v) (w.eval v)=BitStream.low (w.eval v) R [])
    (mb:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) M []):
    let out:=rows 0 m ((program w r modulus data N).rows v)
    (∀i:ℕ,i<data.eval v → out i=m i) ∧
      ∀i<N.eval v,
        view out ((output w data N).eval v+2*w.eval v*i) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.convPair R M i).1 [] ∧
        view out ((output w data N).eval v+2*w.eval v*i+w.eval v) (w.eval v)=
          BitStream.low (w.eval v) (NativeRational.convPair R M i).2 []:=by
  let one:=rows 0 m ((prepare w r modulus data N).rows v)
  let two:=rows 0 one ((NativeEuclidLoop.program w (stateAt w data N) data (output w data N) N).rows v)
  have sv:(stateAt w data N).eval v=data.eval v+w.eval v*N.eval v:=by
    simp only [stateAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have ov:(output w data N).eval v=(stateAt w data N).eval v+2*w.eval v:=by
    simp only [output,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have seed:=prepared w r modulus data N v m R M rf mf rb mb
  have euclid:=NativeEuclidLoop.executed w (stateAt w data N) data (output w data N) N v one R M
    (lt_of_le_of_lt rbnd small) (lt_of_le_of_lt mbnd small) (by omega) (by omega) seed.2.1 seed.2.2
  have qb:∀i<N.eval v,NativeRational.quotientAt R M i≤bound:=by
    intro i _
    exact (Nat.div_le_self _ _).trans (NativeRational.run_bound R M bound rbnd mbnd i).1
  have pair:=NativeConvPairTable.executed w data (output w data N) N v two
    (NativeRational.quotientAt R M) bound qb width (by omega) euclid.2.1
  simp only [program,Family.rows,rows_append]
  refine ⟨fun i hi=>(pair.1 i (by omega)).trans ((euclid.1 i hi).trans (seed.1 i hi)),?_⟩
  intro i hi
  have exactPair:NativeRational.pairFold ((List.range (i+1)).map (NativeRational.quotientAt R M))=
      NativeRational.convPair R M i:=NativeRational.folded R M i
  simpa only [exactPair] using pair.2 i hi

end Paper7.NativeRationalPairPipeline
#print axioms Paper7.NativeRationalPairPipeline.computed
