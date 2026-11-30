import Paper7.NewtonDenseAddressExtent

/-! Obtain the minimizing exponent by scanning the already available modular
difference tensor. Both the optimum and the final graph can share this
single set of original observations. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision Paper7.TreeDescent
open scoped BigOperators

def defect (p : ℕ) (f : Factor p) (z : Word p) : ℕ :=
  if z.val=0 then 0 else f.twos-(strip p z.val).twos

theorem strip_order (p x : ℕ) (pos : 0<x) (fit : x<2^p) :
    (strip p x).twos=x.factorization 2 := by
  obtain ⟨v,o,_⟩ := strip_spec p x pos fit
  let f : Factor p := ⟨(strip p x).twos,(strip p x).oddPart⟩
  exact represents_order (show Represents f x from ⟨_,o,v,rfl⟩)

def fromTensor (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (v : Table (Word p) (shape r n)) :=
  let ns := shape r n
  let bank := prepare p ns
  let fields := Work.collect fun i : Fin ns.prod =>
    let k := (linear ns).symm i
    let f := factorAt p ns bank.bank k
    let z := entry ns v k
    (⟨defect p f.value z,f.operations+(if z.val=0 then 1 else (strip p z.val).tests+1)⟩ : Work ℕ)
  (Finset.univ.sup (fun i : Fin ns.prod => fields.value[i]),fields.operations)

theorem optimum (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (F : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀x,(lift x : Word p)=F x) :
    (fromTensor r n p (differences r n p F).2.value).1=terminalPrice p lift := by
  let ns := shape r n
  let v := (differences r n p F).2.value
  let bank := prepare p ns
  let term (i : Fin ns.prod) := defect p (factorAt p ns bank.bank ((linear ns).symm i)).value
      (entry ns v ((linear ns).symm i))
  let rhs (k : Box n) := if coefficientResidue p lift k=0 then 0 else
      (factorialWeight k).factorization 2-(coefficientResidue p lift k).factorization 2
  have actual (i : Fin ns.prod) : term i=rhs (node r n i) := by
    let k := (linear ns).symm i
    have order := represents_order (factorAt_value p ns k).1
    rw [factorialProduct_eq r n k] at order
    have z := (original_differences r n p F lift h).2.2 (node r n i)
    change entry ns v ((address r n).symm ((address r n) k))=_ at z
    rw [Equiv.symm_apply_apply] at z
    have val : (entry ns v k).val=coefficientResidue p lift (node r n i) := by
      rw [z]
      unfold coefficientResidue
      have t := ZMod.val_intCast (n:=2^p) (mixedDifference lift (node r n i))
      rw [Nat.cast_pow,Nat.cast_ofNat] at t
      exact congrArg Int.toNat t
    change defect p (factorAt p ns bank.bank k).value (entry ns v k)=_
    unfold defect rhs
    by_cases zero : (entry ns v k).val=0
    · rw [←val,if_pos zero,if_pos zero]
    · rw [←val,if_neg zero,if_neg zero,strip_order p _ (Nat.pos_of_ne_zero zero) (ZMod.val_lt _)]
      exact congrArg (·-(entry ns v k).val.factorization 2) order
  have reexpress : (fromTensor r n p v).1=Finset.univ.sup term := by
    simp [fromTensor,Work.collect,term,bank,ns]
  rw [reexpress]
  change Finset.univ.sup term=Finset.univ.sup rhs
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [actual]
    exact Finset.le_sup (Finset.mem_univ _)
  · apply Finset.sup_le
    intro k _
    let i := (node r n).symm k
    have eq : node r n i=k := (node r n).apply_symm_apply k
    rw [←eq,←actual i]
    exact Finset.le_sup (Finset.mem_univ i)

theorem price_work (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (v : Table (Word p) (shape r n)) :
    (fromTensor r n p v).2 ≤ (∏i,n i)*(r+p+1) := by
  dsimp only [fromTensor]
  rw [Work.collect_operations,←(shape_size r n).1]
  calc
    _ ≤ ∑ _i : Fin (shape r n).prod, (r+p+1) := by
      apply Finset.sum_le_sum
      intro i _
      have read := (factorAt_value p (shape r n) ((linear (shape r n)).symm i)).2
      dsimp only
      split
      · rw [read,shape_length]; omega
      · rename_i nz
        have probes := (strip_spec p _ (Nat.pos_of_ne_zero nz) (ZMod.val_lt _)).2.2
        rw [read,shape_length]
        omega
    _ = _ := by simp

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.optimum
#print axioms Paper7.DenseNewton.AddressArithmetic.price_work
