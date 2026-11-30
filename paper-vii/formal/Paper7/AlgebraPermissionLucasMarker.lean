import Paper7.AlgebraPermissionLucasProduct
import Paper7.AlgebraPermissionLucasBudget

/-! Generate the signed marker -2 U_(2d) directly as the lower-left
entry of an integer matrix power. Its signed width is paid for by d;
the marker is never supplied on a separate tape. -/
namespace Paper7.PermissionLucasMarker
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferCompute PermissionTransferFourPower PermissionUniversalPath
def factor:Four:=⟨17,-24,-12,17⟩
def value (d:ℕ):ℤ:= -2*(seq (2*d)).1

theorem entries (d:ℕ):(power eye factor d).c=value d ∧
    (power eye factor d).d=3*(seq (2*d)).1-(seq (2*d)).2:=by
  induction d with
  | zero=>decide
  | succ d ih=>
    let x:=power eye factor d
    change x.c=_ ∧ x.d=_ at ih
    change x.c*17+x.d*(-12)=value (d+1) ∧ x.c*(-24)+x.d*17=3*(seq (2*(d+1))).1-(seq (2*(d+1))).2
    rw [ih.1,ih.2];simp only [value,show 2*(d+1)=2*d+1+1 by omega,seq]
    constructor <;> ring

theorem bound (d:ℕ):(value d).natAbs≤2^(6*d+1):=by
  have h:=(PermissionLucasBudget.abs_bounds (2*d)).1
  change ((-2:ℤ)*(seq (2*d)).1).natAbs≤_
  rw [Int.natAbs_mul];change 2*(seq (2*d)).1.natAbs≤_
  rw [pow_succ,show 6*d=3*(2*d) by omega]
  omega

theorem nonzero_ (d:ℕ) (positive:0<d):value d≠0:=by
  obtain ⟨_,eq⟩:=PermissionLucasBudget.modulus_eq (2*d) (by omega)
  have h:0<modulus (2*d):=(PermissionLucasBudget.modulus_eq (2*d) (by omega)).1
  unfold value;rw [eq];exact mul_ne_zero (by decide) (by exact_mod_cast h.ne')

def program (w base d:Term k):Family k:=PermissionLucasPower.program factor w base d
def address_ (w base d:Term k):=PermissionLucasProduct.mpos w base d
theorem computed (w base d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let t:=rows 0 m ((program w base d).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((address_ w base d).eval v) (w.eval v)=
      encode (w.eval v) (value (d.eval v):Word (w.eval v)):=by
  obtain ⟨old,output⟩:=PermissionLucasPower.computed factor w base d v m
  have c:=output 1 0 (by decide) (by decide)
  change NativeBinary.view _ ((PermissionLucasPower.output w base d).eval v+w.eval v*2) (w.eval v)=
    encode (w.eval v) ((power eye factor (d.eval v)).c:Word (w.eval v)) at c
  have loc:(address_ w base d).eval v=(PermissionLucasPower.output w base d).eval v+w.eval v*2:=by
    change _+(w.times (.constant 2)).eval v=_;rw [Term.times_value];rfl
  dsimp only;rw [loc];exact ⟨old,c.trans (congrArg (fun i:ℤ=>encode (w.eval v) (i:Word (w.eval v))) (entries _).1)⟩

#print axioms entries
#print axioms computed
end Paper7.PermissionLucasMarker
