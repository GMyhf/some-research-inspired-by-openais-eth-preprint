import Paper7.FinitePrecisionHermiteWidth

/-! End-to-end Boolean gate count and binary output length of one
rational Hermite row entry, or of an entire heterogeneous row. -/

namespace Paper7.HermiteWord

open BinaryPanel WordSimulation HermiteEmitter HermiteEmitter.Expr Finset
open scoped BigOperators

variable {I:Type} {Q H B:ℕ} (x:Fin Q→ℤ) (n:Fin Q→ℕ) (bounded:∀i,n i≤H) (i:Fin Q)

def perEntry (Q H B:ℕ) :=
  3*rowSize Q H*panelBudget (H+1) B + B+H*(2*B+2*gateBudget B)+gateBudget B

theorem monotone_panel (J K B:ℕ) (h:J≤K) : panelBudget J B≤panelBudget K B :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)

include bounded in
theorem entry_cost (j:Fin (n i)) : (pair (I:=I) x n i B j.val).gates≤perEntry Q H B := by
  let A:=nodalExpr x n i (.value 0)
  let P:=localExpr x n i j.val
  let D:=(denExpr x n i).power (n i+1)
  have ca:A.nodes≤rowSize Q H:=(nodal_size x n bounded i _ (by decide)).trans base_le_row
  have cp:=local_size x n bounded i j
  have cd:=denominator_size x n bounded i
  have add:=bind_cost .mul (originWord (I:=I) B A) (body x n i B j.val)
  have top:(originWord (I:=I) B A).gates≤rowSize Q H*panelBudget (H+1) B:=
    (origin_cost _).trans (Nat.mul_le_mul ca (monotone_panel _ _ _ (by omega)))
  have bot:(originWord (I:=I) B D).gates≤rowSize Q H*panelBudget (H+1) B:=
    (origin_cost _).trans (Nat.mul_le_mul cd (monotone_panel _ _ _ (by omega)))
  have vec:(lower (I:=I) (n i) B P).gates≤rowSize Q H*panelBudget (H+1) B:=
    (lower_cost _).trans (Nat.mul_le_mul cp (monotone_panel _ _ _ (by have:=bounded i;omega)))
  have read:=horner_cost (J:=n i) (B:=B) (-x i) (n i) 0
  have ch:=Nat.mul_le_mul_right (2*B+2*gateBudget B) (bounded i)
  change (bind .mul (originWord (I:=I) B A) (body x n i B j.val)).gates+(originWord (I:=I) B D).gates≤_
  change (bind .mul (originWord (I:=I) B A) (body x n i B j.val)).gates≤(originWord (I:=I) B A).gates+
    ((lower (I:=I) (n i) B P).gates+(hornerCode (-x i) (n i) B (n i) 0).gates)+gateBudget B at add
  unfold perEntry;rw [Nat.mul_assoc];omega

variable (b:ℕ) (bitsIn:∀h,|x h|≤(2:ℤ)^b)

include bounded bitsIn in
theorem end_to_end (hx:Function.Injective x) (j:Fin (n i)) (u:I→Bool) :
    let W:=outputWidth Q H b
    let code:=pair x n i W j.val
    let y:=code.run u
    let num:=(bitWord (y ∘ Sum.inl)).toInt
    let den:=(bitWord (y ∘ Sum.inr)).toInt
    code.gates≤perEntry Q H W ∧ den≠0 ∧
      NativeHermite.weight (HermiteInteger.nodes x) (HermiteInteger.injective x hx) n i j=(num:ℚ)/den := by
  dsimp only
  refine ⟨entry_cost x n bounded i j,?_⟩
  have eq:=signed x n i bounded b bitsIn j u
  have nEq:=congrArg Prod.fst eq
  have dEq:=congrArg Prod.snd eq
  dsimp only at nEq dEq
  rw [nEq,dEq]
  exact certified x n i hx j

include bounded in
theorem row_cost : (∑i:Fin Q,∑j:Fin (n i),(pair (I:=I) x n i B j.val).gates)≤Q*H*perEntry Q H B := by
  calc
    _≤∑i:Fin Q,∑_j:Fin (n i),perEntry Q H B :=sum_le_sum (fun i _=>sum_le_sum (fun j _=>entry_cost x n bounded i j))
    _≤∑_i:Fin Q,H*perEntry Q H B :=by
      apply sum_le_sum;intro i _;simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (bounded i)
    _=_:=by simp [Nat.mul_assoc]

#print axioms end_to_end
#print axioms row_cost

end Paper7.HermiteWord
