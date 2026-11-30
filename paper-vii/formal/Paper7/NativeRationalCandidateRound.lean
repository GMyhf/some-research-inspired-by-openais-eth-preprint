import Paper7.NativeDeterminantWord
import Paper7.NativeEuclidRound

namespace Paper7.NativeRationalCandidateRound
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (w dst:Term h):Term h:=dst.plus ((.constant 2:Term h).times w)
def program (w r modulus u v dst:Term h):Family h:=
  .seq (NativeDeterminantWord.program w r v modulus u (work w dst))
    (.seq (copyTemplate w (NativeDeterminantWord.output w (work w dst)) dst)
      (copyTemplate w v (dst.plus w)))

theorem later (w d:Term h) (v:Fin h→ℕ):d.eval v≤(NativeDeterminantWord.output w d).eval v:=by
  simp only [NativeDeterminantWord.output,NativeDeterminantWord.diff,NativeDeterminantWord.c2,
    NativeDeterminantWord.p2,NativeDeterminantWord.d2,NativeDeterminantWord.c1,NativeDeterminantWord.p1,
    Term.plus,Term.eval,Bin.eval,acc_term]
  unfold acc
  omega

theorem computed (w r modulus u b dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (R M U B:ℕ)
    (rf:r.eval v+w.eval v≤dst.eval v) (mf:modulus.eval v+w.eval v≤dst.eval v)
    (uf:u.eval v+w.eval v≤dst.eval v) (bf:b.eval v+w.eval v≤dst.eval v)
    (rb:view m (r.eval v) (w.eval v)=BitStream.low (w.eval v) R [])
    (mb:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) M [])
    (ub:view m (u.eval v) (w.eval v)=BitStream.low (w.eval v) U [])
    (bb:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) B []):
    let out:=rows 0 m ((program w r modulus u b dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      view out (dst.eval v) (w.eval v)=encode (w.eval v) (((R:ℤ)*B-(M:ℤ)*U:ℤ):Word (w.eval v)) ∧
      view out (dst.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) B []:=by
  have wv:(work w dst).eval v=dst.eval v+2*w.eval v:=by
    simp only [work,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have lo:=later w (work w dst) v
  let one:=rows 0 m ((NativeDeterminantWord.program w r b modulus u (work w dst)).rows v)
  let two:=rows 0 one (copyRows (w.eval v) ((NativeDeterminantWord.output w (work w dst)).eval v) (dst.eval v))
  have arithmetic:= NativeDeterminantWord.computed w r b modulus u (work w dst) v m
    (R:Word (w.eval v)) (B:Word (w.eval v)) (M:Word (w.eval v)) (U:Word (w.eval v))
    (by omega) (by omega) (by omega) (by omega)
    (by rw [encode_cast];exact rb) (by rw [encode_cast];exact bb)
    (by rw [encode_cast];exact mb) (by rw [encode_cast];exact ub)
  have raw:view one ((NativeDeterminantWord.output w (work w dst)).eval v) (w.eval v)=
      encode (w.eval v) (((R:ℤ)*B-(M:ℤ)*U:ℤ):Word (w.eval v)):=by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using arithmetic.1
  have first:view two (dst.eval v) (w.eval v)=encode (w.eval v) (((R:ℤ)*B-(M:ℤ)*U:ℤ):Word (w.eval v)):=
    (copy_value _ _ _ one (Or.inr (by omega))).trans raw
  have second:view two (b.eval v) (w.eval v)=BitStream.low (w.eval v) B []:=
    (NativeEuclidRound.copied_else _ _ _ _ _ one (Or.inl bf)).trans
      ((below_view m one ((work w dst).eval v) _ _ arithmetic.2 (by omega)).trans bb)
  simp only [program,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  exact ⟨fun i hi=>(copy_other _ _ _ _ two (Or.inl (by omega))).trans
      ((copy_other _ _ _ _ one (Or.inl hi)).trans (arithmetic.2 i (by omega))),
    (NativeEuclidRound.copied_else _ _ _ _ _ two (Or.inl le_rfl)).trans first,
    (copy_value _ _ _ two (Or.inl (by omega))).trans second⟩

end Paper7.NativeRationalCandidateRound
#print axioms Paper7.NativeRationalCandidateRound.computed
