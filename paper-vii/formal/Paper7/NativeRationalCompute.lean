import Paper7.NativeRationalCandidateTable
import Paper7.NativeRationalSelectLoop

namespace Paper7.NativeRationalCompute
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def width (k:Term h):Term h:=k.plus (.constant 1)
def pairs (k data N:Term h):Term h:=NativeRationalPairPipeline.output (width k) data N
def candidates (k data N:Term h):Term h:=(pairs k data N).plus (((.constant 2:Term h).times (width k)).times N)
def output (k data N:Term h):Term h:=(candidates k data N).plus (((.constant 2:Term h).times (width k)).times N)
def program (k r modulus bound data N:Term h):Family h:=
  .seq (NativeRationalPairPipeline.program (width k) r modulus data N)
    (.seq (NativeRationalCandidateTable.program (width k) r modulus (pairs k data N) (candidates k data N) N)
      (NativeRationalSelectLoop.program k (candidates k data N) bound (output k data N) N))

theorem computed (k r modulus bound data N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (R M A limit:ℕ)
    (rbnd:R≤limit) (mbnd:M≤limit) (small:limit<2^(k.eval v+1))
    (pairWidth:(limit+2)^N.eval v<2^(k.eval v+1))
    (candidateWidth:∀i<N.eval v,(NativeRational.candidate R M i).1.natAbs<2^k.eval v ∧
      (NativeRational.candidate R M i).2<2^(k.eval v+1))
    (as_:A<2^(k.eval v+1))
    (rf:r.eval v+(k.eval v+1)≤data.eval v) (mf:modulus.eval v+(k.eval v+1)≤data.eval v)
    (tf:bound.eval v+(k.eval v+1)≤data.eval v)
    (rb:view m (r.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) R [])
    (mb:view m (modulus.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) M [])
    (tb:view m (bound.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) A []):
    let out:=rows 0 m ((program k r modulus bound data N).rows v)
    (∀i:ℕ,i<data.eval v → out i=m i) ∧
      view out ((output k data N).eval v) (2*(k.eval v+1))=
        NativeRational.pairBits (k.eval v+1) (NativeRational.select A (NativeRational.candidate R M) (N.eval v)):=by
  let W:=k.eval v+1
  have wv:(width k).eval v=W:=rfl
  have pv:(pairs k data N).eval v=data.eval v+W*N.eval v+2*W:=by
    simp only [pairs,NativeRationalPairPipeline.output,NativeRationalPairPipeline.stateAt,
      Term.plus,Term.eval,Bin.eval,Term.times_value,wv]
  have cv:(candidates k data N).eval v=(pairs k data N).eval v+2*W*N.eval v:=by
    simp only [candidates,Term.plus,Term.eval,Bin.eval,Term.times_value,wv]
  have ov:(output k data N).eval v=(candidates k data N).eval v+2*W*N.eval v:=by
    simp only [output,Term.plus,Term.eval,Bin.eval,Term.times_value,wv]
  let one:=rows 0 m ((NativeRationalPairPipeline.program (width k) r modulus data N).rows v)
  let two:=rows 0 one ((NativeRationalCandidateTable.program (width k) r modulus (pairs k data N) (candidates k data N) N).rows v)
  have pair:=NativeRationalPairPipeline.computed (width k) r modulus data N v m R M limit rbnd mbnd small pairWidth rf mf rb mb
  have rone:=(below_view m one (data.eval v) _ _ pair.1 rf).trans rb
  have mone:=(below_view m one (data.eval v) _ _ pair.1 mf).trans mb
  have raw:=NativeRationalCandidateTable.computed (width k) r modulus (pairs k data N) (candidates k data N) N v one R M
    (by rw [wv];dsimp [W] at *;omega) (by rw [wv];dsimp [W] at *;omega)
    (by rw [wv,cv]) rone mone pair.2 (N.eval v) le_rfl
  have kept:∀i:ℕ,i<data.eval v → two i=m i:=fun i hi=>(raw.1 i (by omega)).trans (pair.1 i hi)
  have fields:∀i<N.eval v,view two ((candidates k data N).eval v+2*W*i) (2*W)=
      NativeRational.pairBits W (NativeRational.candidate R M i):=by
    intro i hi
    exact NativeRational.pairBits_pack two _ W _ (raw.2 i hi).1 (raw.2 i hi).2
  have threshold:view two (bound.eval v) W=BitStream.low W A []:=
    (below_view m two (data.eval v) _ _ kept tf).trans tb
  have chosen:=NativeRationalSelectLoop.executed k (candidates k data N) bound (output k data N) N v two
    (NativeRational.candidate R M) A candidateWidth as_ (by rw [ov])
    (by dsimp [W] at *;omega) fields threshold
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(chosen.1 i (by omega)).trans (kept i hi),chosen.2⟩

end Paper7.NativeRationalCompute
#print axioms Paper7.NativeRationalCompute.computed
