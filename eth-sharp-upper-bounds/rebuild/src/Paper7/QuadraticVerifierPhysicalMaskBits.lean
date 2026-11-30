import Paper7.QuadraticVerifierPhysicalMaskSum
import Paper7.QuadraticVerifierPhysicalWeightedRows
import Paper7.NativeBinaryWords
import Paper7.NativeBinaryMask

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem ones (r j : ℕ) (cap:j<2^r):(∀i : Fin r,j.testBit i.val=true) ↔ j+1=2^r:=by
  have positive:0<2^r:=pow_pos (by decide) _
  constructor
  · intro all_
    have eq:j=2^r-1:=by
      apply Nat.eq_of_testBit_eq;intro i
      rw [Nat.testBit_two_pow_sub_one]
      by_cases small:i<r
      · simpa only [small,decide_true] using all_ ⟨i,small⟩
      · have bound:2^r≤2^i:=Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small)
        rw [Nat.testBit_lt_two_pow (cap.trans_le bound)];simp [small]
    omega
  · intro eq i;have val_:j=2^r-1:=by omega
    rw [val_,Nat.testBit_two_pow_sub_one];simp only [i.isLt,decide_true]

theorem bit_view (m : ℤ→Bool) (a r num : ℕ):NativeBinary.view m a r=BitStream.low r num [] ↔
    ∀i : Fin r,m (a+i.val:ℕ)=num.testBit i.val:=by
  rw [NativeBinary.view_ofFn,NativeBinary.low_digits,List.ofFn_inj];exact funext_iff

def overflow (R ms : Term k):Formula k:=
  let missing:=Formula.any R (binary (fun b _=>!b) (.bit (ms.up.plus (last k))) (.fixed false))
  binary (fun b _=>!b) missing (.fixed false)

theorem overflow_value (R ms : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound num r : ℕ) (sz:R.eval v=r) (small:num<2^r)
    (data:Mask m bound (ms.eval v) (character r num)):(overflow R ms).Yields v m bound (decide (num+1=2^r)):=by
  let flag:=fun i : Fin r=>!(num.testBit i.val)
  have miss:=bounded R _ v m bound r flag sz (fun i=>by
    let V:=CounterCode.Stmt.Emitter.extend v i.val
    have addr:(ms.up.plus (last k)).eval V=ms.eval v+i.val:=by simp only [V,Term.plus,Term.eval,Bin.eval,Term.lifted,last_value]
    have slot:=data i
    have read_:=bit_yields (ms.up.plus (last k)) V m (addr ▸ slot.1) (by rw [addr,slot.2,character_bit])
    exact binary_results (fun b _=>!b) _ _ read_ (fixed_yields false V m bound))
  have answer:=binary_results (fun b _=>!b) _ _ miss (fixed_yields false v m bound)
  refine ⟨answer.1,answer.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr;simp [flag,←ones r num small]

def flagLine (R ms base : Term k):Family k:=line (.constant 1) base (overflow R.up.up.up ms.up.up.up)

theorem flag_line (R ms base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (r num : ℕ) (sz:R.eval v=r) (small:num<2^r)
    (oldMask:Mask old (base.eval v) (ms.eval v) (character r num)):
    let m:=rows 0 old ((flagLine R ms base).rows v)
    m (base.eval v)=decide (num+1=2^r) ∧ agree (base.eval v) m old:=by
  have write_:=written (.constant 1) base (overflow R.up.up.up ms.up.up.up) v old (fun _=>decide (num+1=2^r)) (by
    intro m prior j _;let V:=env v 0 0 j
    exact overflow_value R.up.up.up ms.up.up.up V m (base.eval v+j) num r ((Cuboid.raised ..).trans sz) small
      (by rw [show ms.up.up.up.eval V=ms.eval v from Cuboid.raised ..];exact mask_lift oldMask prior (Nat.le_add_right ..)))
  refine ⟨?_,write_.2⟩
  simpa only [Nat.add_zero] using write_.1 0 (by change 0<1;decide)

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.flag_line

