import Paper7.NativeAffineWord
import Paper7.AlgebraPermissionEuclideanSweep

namespace Paper7.NativeModularAffine
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def divisionAt (w d:Term h):Term h:=(NativeAffineWord.resultAt w d).plus w
def output (w d:Term h):Term h:=PermissionEuclideanSweep.output w (divisionAt w d)
def program (w a b c modulus d:Term h):Family h:=
  .seq (NativeAffineWord.program w a b c d)
    (PermissionDivisionPrinter.emitter w (NativeAffineWord.resultAt w d) modulus (divisionAt w d))

theorem later (w d:Term h) (v:Fin h→ℕ):d.eval v≤(divisionAt w d).eval v:=by
  simp only [divisionAt,NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt,
    Term.plus,Term.eval,Bin.eval,acc_term]
  unfold acc
  omega

theorem output_later (w d:Term h) (v:Fin h→ℕ):d.eval v≤(output w d).eval v:=
  (later w d v).trans (PermissionEuclideanSweep.later w (divisionAt w d) v)

theorem computed (w a b c modulus d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y z n:ℕ)
    (positive:0<n) (fitValue:x*y+z<2^w.eval v) (fitModulus:n<2^w.eval v)
    (af:a.eval v+w.eval v≤d.eval v) (bf:b.eval v+w.eval v≤d.eval v)
    (cf:c.eval v+w.eval v≤d.eval v) (nf:modulus.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y [])
    (cz:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) z [])
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((program w a b c modulus d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out ((output w d).eval v) (w.eval v)=BitStream.low (w.eval v) ((x*y+z)%n) []:=by
  let mid:=rows 0 m ((NativeAffineWord.program w a b c d).rows v)
  have first:=NativeAffineWord.computed w a b c d v m (x:Word (w.eval v)) (y:Word (w.eval v)) (z:Word (w.eval v))
    af bf cf (by rw [encode_cast];exact ax) (by rw [encode_cast];exact by_) (by rw [encode_cast];exact cz)
  have value:view mid ((NativeAffineWord.resultAt w d).eval v) (w.eval v)=BitStream.low (w.eval v) (x*y+z) []:=by
    rw [first.1,←Nat.cast_mul,←Nat.cast_add,encode_cast]
  have nnow:view mid (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m mid (d.eval v) _ _ first.2 nf).trans nn
  have bound:=later w d v
  have second:=PermissionEuclideanSweep.computed w (NativeAffineWord.resultAt w d) modulus (divisionAt w d)
    v mid (x*y+z) n positive fitValue fitModulus (by rfl) (by omega) value nnow
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(second.1 i (by omega)).trans (first.2 i hi),second.2⟩

theorem arithmetic_bound (n L x y z:ℕ) (size:n<2^L) (xb:x<n) (yb:y<n) (zb:z<n):
    x*y+z<2^(2*L+1):=by
  have xy:x*y<2^L*2^L:=Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.two_pow_pos _)
  have z: z<2^L:=zb.trans size
  have big:2^L≤2^L*2^L:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [pow_succ,show 2*L=L+L by omega,pow_add]
  nlinarith

end Paper7.NativeModularAffine
#print axioms Paper7.NativeModularAffine.computed
#print axioms Paper7.NativeModularAffine.arithmetic_bound
