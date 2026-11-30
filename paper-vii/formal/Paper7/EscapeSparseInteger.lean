import Paper7.EscapeSparseBase
import Paper7.NativeIntegerCRTCentered

/-! An integer input of amplitude 2^b has at most n retained factors.
The signed output decoded at nb+2 bits is the exact integer polynomial. -/
noncomputable section
namespace Paper7.EscapeSparse.Base
open NativeBinary (encode)
open NativeDfsControl.Files (Computes)
open scoped Classical BigOperators

theorem height {n:ℕ} (G:Fin n→Fin n→Bool) (x:Fin n×Fin n→ℤ) (b:ℕ)
    (room:∀e:PermanentEncoding.Edge G,(x e.val).natAbs≤2^b)
    (sparse:(SparseHamiltonian.support (fun e:PermanentEncoding.Edge G=>x e.val)).card≤n):
    (HamiltonianPolynomial.polynomial G x).natAbs≤2^(n*b):=by
  let w (e:PermanentEncoding.Edge G):=x e.val
  let s:=SparseHamiltonian.support w
  rw [←HamiltonianFamily.actual_graph,SparseHamiltonian.family_value _ n
    (HamiltonianFamily.family_card (PermanentEncoding.src G) (PermanentEncoding.dst G)) _ sparse]
  split_ifs
  · change (∏e∈s,w e).natAbs≤_
    rw [show (∏e∈s,w e).natAbs=∏e∈s,(w e).natAbs from map_prod Int.natAbsHom ..]
    calc
      _≤∏_e∈s,2^b:=Finset.prod_le_prod' (fun e _=>room e)
      _=2^(s.card*b):=by simp [pow_mul,Nat.mul_comm]
      _≤2^(n*b):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b sparse)
  · simp

theorem cast_value (p:Base):p.scalar=(HamiltonianPolynomial.polynomial p.graph.edge p.x:ℤ):=by
  simp only [scalar,HamiltonianPolynomial.polynomial,Int.cast_sum,Int.cast_prod]

def readSigned (w:ℕ) (bits:List Bool):Option ℤ:=
  (BitStream.readLow w bits).map (fun a=>NativeIntegerCRT.centered (2^w) a.1)

theorem read_signed (w:ℕ) (x:ℤ) (fit:2*x.natAbs<2^w):
    readSigned w (encode w (x:FinitePrecision.Word w))=some x:=by
  simp only [readSigned,NativeBinary.encode,BitStream.low_inverse _ _ (ZMod.val_lt _) [],Option.map_some,
    Option.some.injEq]
  apply NativeIntegerCRT.centered_unique _ _ _ (ZMod.val_lt _) fit
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]

structure IntegerGrid extends Grid where
  bits:ℕ
  high:w=graph.n*bits+2
  fit:∀e:PermanentEncoding.Edge graph.edge,(x e.val).natAbs≤2^bits

theorem integer_bytes:Computes (fun p:IntegerGrid=>p.toBase.raw)
    (fun p=>encode p.w (HamiltonianPolynomial.polynomial p.graph.edge p.x:ℤ)):=by
  apply (ordinary.reindex IntegerGrid.toGrid).congr
  intro p;exact congrArg (encode p.w) (cast_value p.toBase)

theorem integer_exact (p:IntegerGrid):readSigned p.w (encode p.w p.toBase.scalar)=
    some (HamiltonianPolynomial.polynomial p.graph.edge p.x):=by
  rw [cast_value];apply read_signed
  have b:=height p.graph.edge p.x p.bits p.fit ((SparseHamiltonian.support_from_indices _ p.index p.zero_).trans p.sum)
  rw [p.high,pow_add];norm_num
  have pos:=Nat.two_pow_pos (p.graph.n*p.bits)
  omega

end Paper7.EscapeSparse.Base
#print axioms Paper7.EscapeSparse.Base.integer_bytes
#print axioms Paper7.EscapeSparse.Base.integer_exact
