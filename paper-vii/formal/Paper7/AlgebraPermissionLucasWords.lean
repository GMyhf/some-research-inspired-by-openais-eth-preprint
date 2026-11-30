import Paper7.AlgebraPermissionLucasPower
import Paper7.AlgebraPermissionLucasCoefficients
import Paper7.AlgebraPermissionExposedSliceFile

/-! A fixed ordinary printer receives only the path length. It
creates the two signed Lucas coefficients from the companion and
prints their complete adjacent words, with no supplied modulus. -/
namespace Paper7.PermissionLucasWords
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferFourRows PermissionLucasPower PermissionLucasCoefficients PermissionUniversalPath
  CircuitLanguages Preparation ReductionLanguages

def path:Term 1:=.var 0
def widthT:Term 1:=((Term.constant 3).times path).plus (.constant 3)
def start:Term 1:=(output widthT (.constant 0) path).plus (widthT.times (.constant 2))
def family:Family 1:=program companion widthT (.constant 0) path
def width (d:ℕ):=3*d+3
def data_ (d:ℕ):=let w:=width d
  encode w ((seq d).1:Word w)++encode w ((-(seq d).2:ℤ):Word w)

theorem exact_signed (d:ℕ):
    (((seq d).1:Word (width d)).valMinAbs)=(seq d).1 ∧
    (((-(seq d).2:ℤ):Word (width d)).valMinAbs)= -(seq d).2:=by
  have bounds:=power_two_bound d
  have abs_bound (x:ℤ) (small:|x|≤(2:ℤ)^(3*d)):2*x.natAbs<2^(width d):=by
    apply Int.ofNat_lt.mp;simp only [Int.natCast_mul,Nat.cast_ofNat,Int.natCast_natAbs,Int.natCast_pow]
    rw [width,pow_add]
    have pos:0<(2:ℤ)^(3*d):=by positivity
    norm_num;linarith
  exact ⟨PermissionUniversalDecode.center _ (abs_bound _ bounds.1),
    PermissionUniversalDecode.center _ (abs_bound _ (by rw [abs_neg];exact bounds.2))⟩

theorem computed (d:ℕ) (m:ℤ→Bool):let v:Fin 1→ℕ:=fun _=>d
    view (rows 0 m (family.rows v)) (start.eval v) (width d+width d)=data_ d:=by
  let v:Fin 1→ℕ:=fun _=>d;let w:=width d;let a:=(output widthT (.constant 0) path).eval v
  let t:=rows 0 m (family.rows v)
  have wd:widthT.eval v=w:=by
    change ((Term.constant 3).times path).eval v+3=_;rw [Term.times_value];rfl
  have regs:= (PermissionLucasPower.computed companion widthT (.constant 0) path v m).2
  rw [wd] at regs
  change Holds w a t (PermissionTransferFourPower.power PermissionTransferCompute.eye companion d) at regs
  have left:=regs 1 0 (by decide) (by decide)
  have right:=regs 1 1 (by decide) (by decide)
  change view t (a+w*2) w=encode w ((PermissionTransferFourPower.power PermissionTransferCompute.eye companion d).c:Word w) at left
  change view t (a+w*3) w=encode w ((PermissionTransferFourPower.power PermissionTransferCompute.eye companion d).d:Word w) at right
  have loc:start.eval v=a+w*2:=by change a+(widthT.times (.constant 2)).eval v=_;rw [Term.times_value,wd];rfl
  change view t (start.eval v) (w+w)=_
  rw [loc,view_append,left,show a+w*2+w=a+w*3 by omega,right,(lucas d).1,(lucas d).2];rfl

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀d:ℕ,Fields.bits (f (RawFamily.binarySource (by decide:1≤252) (fun _=>d) []))=data_ d:=by
  obtain ⟨D,o,f,C,e,time,printed⟩:=PermissionExposedSliceFile.ordinary family (by decide) start (widthT.plus widthT)
  refine ⟨D,o,f,C,e,time,?_⟩;intro d
  let v:Fin 1→ℕ:=fun _=>d
  have wd:widthT.eval v=width d:=by
    change ((Term.constant 3).times path).eval v+3=_;rw [Term.times_value];rfl
  have sz:(widthT.plus widthT).eval v=width d+width d:=congrArg₂ Nat.add wd wd
  exact (printed v []).trans (sz.symm ▸ computed d (memory []))

#print axioms exact_signed
#print axioms ordinary
end Paper7.PermissionLucasWords
