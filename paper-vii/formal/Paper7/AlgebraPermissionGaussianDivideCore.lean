import Paper7.AlgebraPermissionGaussianNegate
import Paper7.AlgebraPermissionDivisionPrinter

/-! An exact signed quotient on arbitrary in-memory magnitude
slices. The quotient's sign is computed from the two original sign
bits and its signed residue is written to a fresh ordinary row block. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionGaussianDivideCore
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionSign PermissionDivisionSweep

def flag (w d:ℕ):=base w d (w+1)
def out (w d:ℕ):=PermissionGaussianNegate.out w (flag w d+1)
def end_ (w d:ℕ):=out w d+w
def code_ (w a b sa sb d:ℕ):List Row:=
  rows_ w a b d++[gate sa sb (flag w d) Bool.xor]++
    PermissionGaussianNegate.code_ w (qslot w d w) (flag w d) (flag w d+1)
def flagT (w d:Term k):=PermissionDivisionPrinter.baseT w d (w.plus (.constant 1))
def outT (w d:Term k):=PermissionGaussianNegate.oT w ((flagT w d).plus (.constant 1))
def endT (w d:Term k):=(outT w d).plus w
def emit (w a b sa sb d:Term k):Family k:=
  .seq (PermissionDivisionPrinter.emitter w a b d) (.seq (gateTemplate sa sb (flagT w d) Bool.xor)
    (PermissionGaussianNegate.emit w (PermissionDivisionPrinter.qT w d w) (flagT w d) ((flagT w d).plus (.constant 1))))

theorem printed (w a b sa sb d:Term k) (v:Fin k→ℕ):(emit w a b sa sb d).rows v=
    code_ (w.eval v) (a.eval v) (b.eval v) (sa.eval v) (sb.eval v) (d.eval v):=by
  simp only [emit,Family.rows,PermissionDivisionPrinter.printed,PermissionGaussianNegate.printed,gateTemplate,
    Term.eval,Term.plus,Bin.eval,Term.times_value,PermissionDivisionPrinter.qT,PermissionDivisionPrinter.quoT,
    PermissionDivisionPrinter.tempT,PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,
    PermissionDivisionPrinter.baseT,flagT,flag,qslot,base,PermissionDivisionPhase.quo,PermissionDivisionPhase.temp,
    PermissionDivisionPhase.sub,PermissionDivisionPhase.sel,PermissionDivisionSelect.dest,
    PermissionDivisionPhase.stride,code_,gate,List.append_assoc,List.singleton_append]

theorem signed (w:ℕ) (x y:ℤ) (nz:y≠0) (div:y∣x):
    (if (neg x).xor (neg y) then -((x/y).natAbs:Word w) else ((x/y).natAbs:Word w))=((x/y:ℤ):Word w):=by
  by_cases zero:x/y=0
  · rw [zero];simp
  · have mag:0<(x/y).natAbs:=Int.natAbs_pos.mpr zero
    obtain ⟨size,sign_,_⟩:=exact_ x y nz div
    rw [size] at sign_
    simp only [signBit,mag,decide_true,Bool.and_true] at sign_
    rw [sign_];exact PermissionGaussianSignedWord.signed .. 

theorem value (w a b sa sb d:ℕ) (x y:ℤ) (m:ℤ→Bool) (nz:y≠0) (div:y∣x)
    (xw:x.natAbs<2^w) (yw:y.natAbs<2^w) (ha:a+w≤d) (hb:b+w≤d) (hsa:sa<d) (hsb:sb<d)
    (av:view m a w=BitStream.low w x.natAbs []) (bv:view m b w=BitStream.low w y.natAbs [])
    (ax:m sa=neg x) (by_:m sb=neg y):
    let R:=rows 0 m (code_ w a b sa sb d)
    (∀i:ℕ,i<d→ R i=m i) ∧ view R (out w d) w=encode w ((x/y:ℤ):Word w):=by
  let q:=qslot w d w
  let f:=flag w d
  let s:=rows 0 m (rows_ w a b d)
  let t:=writeRow 0 s (gate sa sb f Bool.xor)
  obtain ⟨keep,res,_⟩:=run_value w a b d x.natAbs y.natAbs m (Int.natAbs_pos.mpr nz) xw yw ha hb av bv
  have bound:q+w≤f:=(bounds w d w).1
  have df:d≤f:=(bounds w d (w+1)).2.2
  have before (i:ℕ) (hi:i<f):t i=s i:=by simp (disch:=omega) [t,gate_value,if_neg]
  have bit:t f=(neg x).xor (neg y):=by simp [t,gate_value,s,keep sa hsa,keep sb hsb,ax,by_]
  have qv:view t q w=encode w ((x/y).natAbs:Word w):=by
    rw [encode_cast]
    exact (below_view s t f q w before bound).trans (res.trans (congrArg (fun z=>BitStream.low w z []) (exact_ x y nz div).1))
  simp only [code_,rows_append,rows]
  change (∀i:ℕ,i<d → rows 0 t _ i=m i) ∧ view (rows 0 t _) (PermissionGaussianNegate.out w (f+1)) w=_
  refine ⟨fun i lo=>(PermissionGaussianNegate.before w q f (f+1) t i (by omega)).trans ((before i (by omega)).trans (keep i lo)),?_⟩
  rw [PermissionGaussianNegate.word w q f (f+1) t _ (by omega) (by omega) qv,bit,signed w x y nz div]

#print axioms printed
#print axioms signed
#print axioms value
end Paper7.PermissionGaussianDivideCore
