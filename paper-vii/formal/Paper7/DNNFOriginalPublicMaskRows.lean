import Paper7.WordMultiTapeFormulaFresh
import Paper7.WordMultiTapeTableauCheck
import Paper7.WordMultiTapeTableauEnumeration

/-! All assignment digits are synthesized from the row ordinal.
Paired columns 2r and 2r+1 have known low bits and share the digits
of r above bit zero. Only addition and doubling enter public addresses. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter

def address (base R j r : ℕ):=base+j*(R+R)+r
def operand (b R j r : Term d):=(b.plus (j.times (R.plus R))).plus r
theorem operand_value (b R j r : Term d) (v : Fin d→ℕ) :
    (operand b R j r).eval v=address (b.eval v) (R.eval v) (j.eval v) (r.eval v):=by
  simp only [operand,Term.plus,Term.eval,Bin.eval,Term.times_value,address]

def refMem (old : ℤ→Bool) (b R : ℕ) (z : ℤ) : Bool:=
  if (b:ℤ)≤z then
    let i:=z.toNat-b
    (i%(R+R)).testBit (i/(R+R))
  else old z

theorem digit (m : ℤ→Bool) (b R j r : ℕ) (lim : r<R+R) : refMem m b R (address b R j r)=r.testBit j:=by
  let p:=R+R
  have pos : 0<p:=Nat.zero_lt_of_lt lim
  have index_:b+j*p+r-b=j*p+r:=by omega
  have mod_ : (j*p+r)%p=r:=by rw [Nat.add_comm,Nat.mul_comm j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lim]
  have div_ : (j*p+r)/p=j:=by rw [Nat.add_comm,Nat.mul_comm j,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lim,Nat.zero_add]
  have located : (b:ℤ)≤((b+j*p+r:ℕ):ℤ):=by exact_mod_cast (show b≤b+j*p+r from by omega)
  unfold refMem
  have yes : (b:ℤ)≤((address b R j r:ℕ):ℤ):=located
  rw [if_pos yes]
  simp only [Int.toNat_natCast]
  change ((b+j*p+r-b)%p).testBit ((b+j*p+r-b)/p)=_
  rw [index_,mod_,div_]

def pairTarget (r : Term d) (odd : Bool):=(r.plus r).plus (.constant (if odd then 1 else 0))
def pairSource (b R j r : Term d) (odd : Bool) : Formula d:=
  .branch j (.constant 0) (.fixed odd) (.bit (operand b R (j.minus (.constant 1)) r))
def entry (b R j r : Term d) (odd : Bool) : Schema d:=.set (operand b R j (pairTarget r odd)) (pairSource b R j r odd)

theorem target_value (r : Term d) (odd : Bool) (v : Fin d→ℕ) : (pairTarget r odd).eval v=r.eval v+r.eval v+(if odd then 1 else 0):=rfl

theorem entry_correct (m : ℤ→Bool) (b R j r : Term d) (v : Fin d→ℕ) (odd : Bool) (row : r.eval v<R.eval v) :
    let i:=r.eval v+r.eval v+(if odd then 1 else 0)
    let pos:=address (b.eval v) (R.eval v) (j.eval v) i
    let ref:=refMem m (b.eval v) (R.eval v)
    UniformTableau.correctAt ref ⟨pos,(pairSource b R j r odd).tree v⟩:=by
  let i:=r.eval v+r.eval v+(if odd then 1 else 0)
  have pair : i<R.eval v+R.eval v:=by dsimp [i];split <;> omega
  have loc:=digit m (b.eval v) (R.eval v) (j.eval v) i pair
  have half : i/2=r.eval v:=by dsimp [i];split <;> omega
  have parity : i%2=(if odd then 1 else 0):=by dsimp [i];split <;> omega
  have treeEq : (pairSource b R j r odd).tree v=
      if j.eval v=0 then .fixed odd else .bit (address (b.eval v) (R.eval v) (j.eval v-1) (r.eval v)):=by
    simp only [pairSource,Formula.tree,Term.eval,operand_value,Term.minus,Bin.eval]
  change ((pairSource b R j r odd).tree v).above (address (b.eval v) (R.eval v) (j.eval v) i) ∧
    ((pairSource b R j r odd).tree v).value (refMem m (b.eval v) (R.eval v))=_
  rw [loc,treeEq]
  cases which:j.eval v with
  | zero=>
    simp only [if_true,Expr.above,Expr.value,true_and,Nat.testBit_zero,parity]
    cases odd <;> rfl
  | succ h=>
    simp only [Nat.succ_ne_zero,if_false,Expr.above,Expr.value,Nat.add_sub_cancel,Nat.testBit_succ,half]
    rw [digit m (b.eval v) (R.eval v) h (r.eval v) (by omega)]
    simp only [and_true,address,Nat.succ_mul];omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable.entry_correct
