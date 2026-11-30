import Paper7.AlgebraPermissionPhysicalCost

/-! Each of the 64 physical owners has an explicit local Boolean circuit
for its group factor. A shared product returns the actual retained word. -/

namespace Paper7.PermissionEncoderCircuit

open PermissionPacking BinaryPanel WordSimulation
open scoped BigOperators Classical

variable {I : Type} {p : ℕ}

def single (q k : ℕ) (v : I) : Code I q := Block.vector q (fun j =>
  if j.val=k then Block.input v else .constant false)

theorem single_run (q k : ℕ) (v : I) (x : I → Bool) :
    (single q k v).run x = enc q (((x v).toNat*2^k:ℕ):ℤ) := by
  funext j
  rw [single,Block.run_vector]
  change _ = (BitVec.ofInt q (((x v).toNat*2^k:ℕ):ℤ)).getLsbD j.val
  rw [BitVec.ofInt_natCast,BitVec.getLsbD_ofNat]
  by_cases h : j.val=k
  · subst k; cases c : x v <;> simp [c,j.isLt]
  · have no : k ≠ j.val := Ne.symm h
    simp only [if_neg h,Block.run,decide_eq_true j.isLt,Bool.true_and]
    cases c : x v <;> simp [no]

theorem single_cost (q k : ℕ) (v : I) : (single q k v).gates ≤ q := by
  rw [single,Block.gates_vector]
  have bound (j : Fin q) : (if j.val=k then Block.input v else Block.constant false).gates ≤ 1 := by
    split <;> simp [Block.gates]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)

variable (index : I ≃ Fin p) (owner : I → Fin 64)
abbrev Local (g : Fin 64) := {i : I // owner i = g}

def term (q : ℕ) (g : Fin 64) (j : Fin p) : Code (Local owner g) q :=
  if h : owner (index.symm j) = g then single q (p+j.val) ⟨index.symm j,h⟩ else literal q 0

def localFactor (q : ℕ) (g : Fin 64) : Code (Local owner g) q :=
  bind .add (literal q 1) (accumulate p (term index owner q g))

theorem local_cost (q : ℕ) (g : Fin 64) :
    (localFactor index owner q g).gates ≤ 2*q+p*(q+gateBudget q)+gateBudget q := by
  have each (j : Fin p) : (term index owner q g j).gates ≤ q := by
    unfold term; split
    · exact single_cost .. 
    · rw [literal_cost]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have h := sum_cost p (term index owner q g)
  have c := bind_cost .add (literal (I:=Local owner g) q 1) (accumulate p (term index owner q g))
  rw [literal_cost] at c
  exact c.trans (by nlinarith only [sum,h])

variable [Fintype I]

theorem local_run (q : ℕ) (g : Fin 64) (x : Local owner g → Bool) :
    (localFactor index owner q g).run x = enc q ((factor index owner g x):ℤ) := by
  let z (i : I) : ℕ := if h : owner i=g then (x ⟨i,h⟩).toNat * 2^(p+(index i).val) else 0
  have localValue (j : Fin p) : (term index owner q g j).run x = enc q ((z (index.symm j)):ℤ) := by
    unfold term
    split
    · next h => simpa only [z,dif_pos h,Equiv.apply_symm_apply] using single_run q (p+j.val) ⟨index.symm j,h⟩ x
    · next h => simpa only [z,dif_neg h,Nat.cast_zero] using literal_run (B:=q) 0 x
  have sum := sum_run p _ x (fun j => (z (index.symm j):ℤ)) localValue
  have grouping : ∑ j, z (index.symm j) = 2^p*payload index owner g x := by
    rw [index.symm.sum_comp]
    unfold payload
    rw [Finset.mul_sum]
    rw [←Fintype.sum_subtype_add_sum_subtype (fun i : I => owner i=g) z]
    have omitted (j : {i:I // ¬owner i=g}) : z j.val = 0 := by simp [z,j.property]
    simp only [omitted,Finset.sum_const_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [z,dif_pos j.property,pow_add]
    ring
  have total : ∑ j, (z (index.symm j):ℤ) = ((2^p*payload index owner g x:ℕ):ℤ) := by exact_mod_cast grouping
  rw [total] at sum
  simpa only [localFactor,BinaryPanel.arithmetic,factor,Nat.cast_add,Nat.cast_one] using
    bind_run .add (literal q 1) _ x (literal_run _ _) sum

def product {m q : ℕ} : (Fin m → Code I q) → Code I q := fun cs =>
  match m with
  | 0 => literal q 1
  | n+1 => bind .mul (cs 0) (product (m:=n) (fun j => cs j.succ))

omit [Fintype I] in
theorem product_run {q : ℕ} (m : ℕ) (cs : Fin m → Code I q) (x : I→Bool) (v : Fin m → ℤ)
    (h : ∀ j, (cs j).run x = enc q (v j)) : (product cs).run x = enc q (∏ j, v j) := by
  induction m with
  | zero => simp [product,literal_run]
  | succ n ih =>
    rw [product,Fin.prod_univ_succ]
    exact bind_run .mul _ _ x (h 0) (ih _ _ (fun j => h j.succ))

omit [Fintype I] in
theorem product_cost {q b : ℕ} (m : ℕ) (cs : Fin m → Code I q) (h : ∀ j, (cs j).gates ≤ b) :
    (product cs).gates ≤ q + m*(b+gateBudget q) := by
  induction m with
  | zero => simp [product,literal_cost]
  | succ n ih =>
    rw [product]
    have old := ih (fun j => cs j.succ) (fun j => h j.succ)
    exact (bind_cost ..).trans (by rw [Nat.succ_mul]; have := h 0; omega)

def encode (q : ℕ) : Code I q := product (fun g : Fin 64 =>
  Block.seq (.wire (fun v : Local owner g => v.val)) (localFactor index owner q g))

theorem encode_run (q : ℕ) (x : I→Bool) :
    (encode index owner q).run x = enc q ((high q index owner x).val:ℤ) := by
  have prod := product_run (q:=q) 64 (fun g => Block.seq (.wire (fun v : Local owner g => v.val)) (localFactor index owner q g))
    x (fun g => (factor index owner g (fun v => x v.val):ℤ)) (fun g => local_run index owner q g _)
  have E : enc q ((aggregate index owner x):ℤ) = enc q ((high q index owner x).val:ℤ) := by
    apply PermissionBlockFeatures.residue
    change _ ≡ ((aggregate index owner x % 2^q:ℕ):ℤ) [ZMOD _]
    rw [Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat]
    exact (Int.mod_modEq ..).symm
  exact prod.trans (by simpa only [aggregate,Nat.cast_prod] using E)

omit [Fintype I] in
theorem encode_cost (q : ℕ) : (encode index owner q).gates ≤
    q+64*((2*q+p*(q+gateBudget q)+gateBudget q)+gateBudget q) :=
  product_cost 64 _ (fun g => (Nat.zero_add _).le.trans (local_cost index owner q g))

#print axioms local_cost
#print axioms local_run
#print axioms encode_run
#print axioms encode_cost

end Paper7.PermissionEncoderCircuit
