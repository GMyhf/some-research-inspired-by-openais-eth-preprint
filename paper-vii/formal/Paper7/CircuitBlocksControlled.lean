import Paper7.CircuitBlocksQuadraticTable

/-! Arbitrary explicit control circuits choose which arbitrary dense
quadratic forms to XOR. Fixing only the controls leaves a single
computed quadratic equation for either output bit. -/

namespace Paper7.CircuitBlocks.Control
open SharedCircuit TruthCNF TruthComposition QuadraticVerifier SelectedIndex RankReduction
open scoped BigOperators

abbrev Term (b n : ℕ) := Circuit (Fin b) × Poly n

def name (f : I→J) (c : Circuit I) : Circuit J :=
  ⟨c.length,SelectedSamples.renameProgram f c.body,c.output⟩

theorem name_value (f : I→J) (c : Circuit I) (x : J→Bool) : (name f c).eval x=c.eval (x ∘ f) :=
  congrFun (SelectedSamples.renameProgram_value f c.body x) c.output

def full : List (Term b n)→Circuit (Fin b⊕Fin n)
  | [] => constant false
  | (h,q)::ts => combine Bool.xor (combine (·&&·) (name Sum.inl h) (name Sum.inr (table q))) (full ts)

def scalar (a : F) : Poly n := poly a (fun _ => 0) (fun _ _ => 0)

theorem scalar_eval (a : F) (y : X n) : (scalar a).eval y=a := by simp [scalar,Poly.eval,dot,bil]

def collapse (u : Fin b→Bool) : List (Term b n)→Poly n
  | [] => scalar 0
  | (h,q)::ts => if h.eval u then plus q (collapse u ts) else collapse u ts

def privateInput (y : X n) (i : Fin n) := bitEquiv.symm (y i)

theorem residual_eq (ts : List (Term b n)) (u : Fin b→Bool) (y : X n) :
    charValue (full ts) (Sum.elim u (privateInput y))=(collapse u ts).eval y := by
  induction ts with
  | nil => exact (scalar_eval 0 y).symm
  | cons t ts ih =>
    obtain ⟨h,q⟩ := t
    rw [full,charValue,combine_eval,xor_bit,combine_eval,and_bit,name_value,name_value]
    change bitEquiv (h.eval u)*charValue (table q) (privateInput y)+
      charValue (full ts) (Sum.elim u (privateInput y))=_
    rw [table_value,ih]
    simp only [privateInput,Equiv.apply_symm_apply]
    cases eq : h.eval u <;> simp [collapse,eq,plus_eval,bitEquiv,GateRows.bit]

def row (ts : List (Term b n)) (u : Fin b→Bool) (target : Bool) :=
  plus (collapse u ts) (scalar (bitEquiv target))

theorem row_zero (ts : List (Term b n)) (u : Fin b→Bool) (target : Bool) (y : X n) :
    (row ts u target).eval y=0 ↔ (full ts).eval (Sum.elim u (privateInput y))=target := by
  rw [row,plus_eval,scalar_eval,CharTwo.add_eq_zero,←residual_eq]
  exact bitEquiv.injective.eq_iff

def computed (ts : List (Term b n)) (u : Fin b→Bool) (target : Bool) := reduce n [row ts u target]

theorem local_count (ts : List (Term b n)) (u : Fin b→Bool) (target : Bool) :
    (computed ts u target).streamValue=(Nat.card {y : X n //
      (full ts).eval (Sum.elim u (privateInput y))=target}:ℤ) := by
  rw [computed,stream_correct]
  apply congrArg (fun m:ℕ => (m:ℤ))
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro y
  simp [mem_zeroSet,Holds,row_zero]

def caseEquiv (ts : List (Term b n)) (target : Bool) :
    {x : Fin b⊕Fin n→Bool // (full ts).eval x=target} ≃ ((u : Fin b→Bool) ×
      {y : X n // (full ts).eval (Sum.elim u (privateInput y))=target}) where
  toFun x := ⟨x.val ∘ Sum.inl,⟨fun i => bitEquiv (x.val (.inr i)),by
    convert x.property using 2
    funext j
    cases j <;> simp [privateInput]⟩⟩
  invFun e := ⟨Sum.elim e.1 (privateInput e.2.val),e.2.property⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    cases j <;> simp [privateInput]
  right_inv e := by
    obtain ⟨u,y,hy⟩ := e
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext i
    exact bitEquiv.apply_symm_apply (y i)

def counted (ts : List (Term b n)) (target : Bool) := ∑u:Fin b→Bool,(computed ts u target).streamValue

theorem original_count (ts : List (Term b n)) (target : Bool) :
    counted ts target=(Nat.card {x : Fin b⊕Fin n→Bool // (full ts).eval x=target}:ℤ) := by
  rw [counted,Nat.card_congr (caseEquiv ts target),Nat.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun u _ => local_count ts u target)

theorem all_masks (ts : List (Term b n)) (target : Bool) :
    (∑u:Fin b→Bool,(computed ts u target).masks)≤2^(b+1) := by
  have h (u : Fin b→Bool) : (computed ts u target).masks≤2 := (computed ts u target).mask_le
  simpa [pow_succ] using Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h u)

theorem full_length (ts : List (Term b n)) :
    (full ts).length=(ts.map (fun t => t.1.length+6*n^2+6*n+7)).sum+1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h,q⟩ := t
    simp [full,combine_length,name,table_length,ih]
    omega

end Paper7.CircuitBlocks.Control
#print axioms Paper7.CircuitBlocks.Control.original_count
#print axioms Paper7.CircuitBlocks.Control.all_masks
