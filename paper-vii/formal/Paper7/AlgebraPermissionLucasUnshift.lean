import Paper7.AlgebraPermissionTransferSignedResize
import Paper7.NativeBinaryGeometrySplit

/-! Remove the exact power of two from a centered signed source word.
After physical sign extension the quotient is precisely the upper
window of the new word, even when the integer is negative. -/
namespace Paper7.PermissionLucasUnshift
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem word_value (k w:ℕ) (y:ℤ):
    ((((2:ℤ)^k*y:ℤ):Word (k+w)).val)=2^k*(y:Word w).val:=by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.val_intCast,ZMod.val_intCast,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,Int.mul_emod_mul_of_pos _ _ (by positivity)]

theorem quotient (a k w:ℕ) (m:ℤ→Bool) (y:ℤ)
    (bits:view m a (k+w)=encode (k+w) (((2:ℤ)^k*y:ℤ):Word (k+w))):
    view m (a+k) w=encode w (y:Word w):=by
  rw [view_append,encode,word_value,NativeBinaryGeometrySplit.low_split,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at bits
  exact (List.append_inj bits (by simp only [view_length,BitStream.low_length,List.length_nil,Nat.add_zero])).2

def temp (k w:Term n):=k.plus w
def p (a:Term n):=a.plus (.constant 1)
def start (a k w base:Term n):=PermissionTransferSignedResize.outputT (p a) (temp k w) base
def output (a k w base:Term n):=(start a k w base).plus k
def family (a k w src base:Term n):=PermissionTransferSignedResize.emit a (temp k w) src base
theorem later (a k w base:Term n) (v:Fin n→ℕ):base.eval v≤(output a k w base).eval v:=by
  change _≤(PermissionTransferSignedResize.outputT _ _ base).eval v+k.eval v
  rw [PermissionTransferSignedResize.out_eval]
  unfold PermissionTransferSignedResize.output PermissionTransferSignedResize.center PermissionGaussianNegate.out
    PermissionGaussianNegate.mux PermissionGaussianNegate.scratch
  omega

theorem computed (a k w src base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (y:ℤ)
    (small:((2:ℤ)^(k.eval v)*y).natAbs<2^(a.eval v)) (fit:src.eval v+(p a).eval v≤base.eval v)
    (av:view m (src.eval v) ((p a).eval v)=encode ((p a).eval v) (((2:ℤ)^(k.eval v)*y:ℤ):Word ((p a).eval v))):
    let t:=rows 0 m ((family a k w src base).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((output a k w base).eval v) (w.eval v)=encode (w.eval v) (y:Word (w.eval v)):=by
  let A:=a.eval v;let K:=k.eval v;let W:=w.eval v;let d:=base.eval v;let src_:=src.eval v
  let t:=rows 0 m (PermissionTransferSignedResize.code_ A (K+W) src_ d)
  have run:=PermissionTransferSignedResize.value A (K+W) src_ d m ((2:ℤ)^K*y) small fit av
  have pos:(output a k w base).eval v=PermissionTransferSignedResize.output (A+1) (K+W) d+K:=by
    change (PermissionTransferSignedResize.outputT _ _ _).eval v+K=_;rw [PermissionTransferSignedResize.out_eval];rfl
  dsimp only;rw [family,PermissionTransferSignedResize.printed,pos]
  exact ⟨run.1,quotient _ K W t y run.2⟩

#print axioms computed
#print axioms quotient
end Paper7.PermissionLucasUnshift
